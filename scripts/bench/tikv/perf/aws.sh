#!/usr/bin/env bash
# [TiKV perf] The AWS cluster of docs/ghost-log/tikv/perf.md §2: three TiKV nodes (c6id.4xlarge, data on the local
# NVMe), PD + TiDB on one c7i.8xlarge, the client on a c7i.4xlarge, in one cluster placement group in us-east-1a
# (the TiKV nodes fall back to the zone outside it when the group has no capacity, as in run 3, §7).
#
#   aws.sh up STATE        security group, placement group, instances; NVMe mounted; the client's ssh key on every
#                          node; the client's tools (sysbench, mysql, tiup with pd/tidb, go-ycsb); STATE records it all
#   aws.sh push STATE DIR  DIR/<build>/tikv-server and cluster.py to the client (~/bins, ~/cluster.py)
#   aws.sh down STATE      terminate every instance, then delete the placement group and the security group
#
# AWS CLI profile `orperf`, key pair `swiftpaxos` (~/.ssh/swiftpaxos.pem). Tag Project=tkperf on everything.
set -euo pipefail
A="aws --profile orperf --region us-east-1"
export PATH=$HOME/.local/bin:$PATH
AMI=ami-0d6dd9e8265d48906          # Ubuntu 24.04 (noble) amd64, us-east-1
KEY=$HOME/.ssh/swiftpaxos.pem
K="-i $KEY -o StrictHostKeyChecking=no -o BatchMode=yes -o ConnectTimeout=10"
HERE="$(cd "$(dirname "$0")" && pwd)"
cmd=$1; STATE=$2
get() { sed -n "s/^$1=//p" "$STATE"; }

launch() {  # type count name disk [placement]
  $A ec2 run-instances --image-id $AMI --instance-type $1 --count $2 --key-name swiftpaxos \
    --security-group-ids "$(get sg)" --placement "$5" \
    --block-device-mappings "DeviceName=/dev/sda1,Ebs={VolumeSize=$4,VolumeType=gp3,DeleteOnTermination=true}" \
    --tag-specifications "ResourceType=instance,Tags=[{Key=Project,Value=tkperf},{Key=Name,Value=tkperf-$3}]" \
    --query 'Instances[].InstanceId' --output text
}

case $cmd in
up)
  : > "$STATE"
  VPC=$($A ec2 describe-vpcs --filters Name=isDefault,Values=true --query 'Vpcs[0].VpcId' --output text)
  MYIP=$(curl -s https://checkip.amazonaws.com)
  SG=$($A ec2 create-security-group --group-name tkperf-sg --description "TiKV perf (ghost-log): ssh from one IP + intra-group" \
       --vpc-id $VPC --tag-specifications 'ResourceType=security-group,Tags=[{Key=Project,Value=tkperf}]' --query GroupId --output text)
  $A ec2 authorize-security-group-ingress --group-id $SG --protocol tcp --port 22 --cidr $MYIP/32 > /dev/null
  $A ec2 authorize-security-group-ingress --group-id $SG --protocol -1 --source-group $SG > /dev/null
  echo "sg=$SG" >> "$STATE"
  $A ec2 create-placement-group --group-name tkperf-pg --strategy cluster \
    --tag-specifications 'ResourceType=placement-group,Tags=[{Key=Project,Value=tkperf}]' > /dev/null
  echo "pg=tkperf-pg" >> "$STATE"
  PG="AvailabilityZone=us-east-1a,GroupName=tkperf-pg"
  T=$(launch c6id.4xlarge 3 tikv 30 "$PG" 2>/dev/null) || { echo "no TiKV capacity in the group: outside it"; T=$(launch c6id.4xlarge 3 tikv 30 "AvailabilityZone=us-east-1a"); echo "tikv_in_pg=no" >> "$STATE"; }
  D=$(launch c7i.8xlarge 1 tidb 50 "$PG")
  C=$(launch c7i.4xlarge 1 client 50 "$PG")
  echo "tikv=$T" >> "$STATE"; echo "tidb=$D" >> "$STATE"; echo "client=$C" >> "$STATE"
  $A ec2 wait instance-running --instance-ids $T $D $C
  ip() { $A ec2 describe-instances --instance-ids "$@" --query "Reservations[].Instances[].$IPF" --output text; }
  IPF=PublicIpAddress; echo "tikv_pub=$(ip $T | tr '\t' ' ')" >> "$STATE"; echo "tidb_pub=$(ip $D)" >> "$STATE"; echo "client_pub=$(ip $C)" >> "$STATE"
  IPF=PrivateIpAddress; echo "tikv_priv=$(ip $T | tr '\t' ',')" >> "$STATE"; echo "tidb_priv=$(ip $D)" >> "$STATE"
  cat "$STATE"
  for h in $(get tikv_pub) $(get tidb_pub) $(get client_pub); do
    for i in $(seq 30); do ssh $K ubuntu@$h true < /dev/null 2>/dev/null && break; sleep 5; done
  done
  for h in $(get tikv_pub); do
    ssh $K ubuntu@$h 'D=$(lsblk -d -n -o NAME,MODEL | grep "Instance Storage" | cut -d" " -f1 | head -1); sudo mkfs.ext4 -q -F /dev/$D && sudo mkdir -p /mnt/nvme && sudo mount -o noatime /dev/$D /mnt/nvme && sudo chown ubuntu /mnt/nvme && echo "$(hostname): $(df -h /mnt/nvme | tail -1)"' < /dev/null &
  done; wait
  CLI=$(get client_pub)
  PUB=$(ssh $K ubuntu@$CLI 'test -f ~/.ssh/id_ed25519 || ssh-keygen -q -t ed25519 -N "" -f ~/.ssh/id_ed25519 < /dev/null; cat ~/.ssh/id_ed25519.pub' < /dev/null)
  for h in $(get tikv_pub) $(get tidb_pub); do echo "$PUB" | ssh $K ubuntu@$h 'cat >> ~/.ssh/authorized_keys'; done
  ssh $K ubuntu@$CLI "for h in $(get tikv_priv | tr ',' ' ') $(get tidb_priv); do ssh -o StrictHostKeyChecking=no -o BatchMode=yes ubuntu@\$h hostname < /dev/null; done" < /dev/null
  ssh $K ubuntu@$CLI 'set -e; sudo DEBIAN_FRONTEND=noninteractive apt-get update -q > ~/apt.log 2>&1; sudo DEBIAN_FRONTEND=noninteractive apt-get install -y -q sysbench mysql-client golang-go make >> ~/apt.log 2>&1
    curl -sSf https://tiup-mirrors.pingcap.com/install.sh | sh > ~/tiup-install.log 2>&1
    ~/.tiup/bin/tiup install cluster pd:v8.5.8 tidb:v8.5.8 > ~/tiup-comp.log 2>&1
    git clone -q --depth 1 https://github.com/pingcap/go-ycsb.git ~/go-ycsb && cd ~/go-ycsb && make > ~/goycsb-build.log 2>&1
    sysbench --version; ~/.tiup/bin/tiup --version | head -1; ls ~/go-ycsb/bin/go-ycsb' < /dev/null
  echo "pd=$(get tidb_priv)" >> "$STATE"
  ssh $K ubuntu@$CLI "echo $(get tidb_priv) > ~/tkperf-pd" < /dev/null
  ;;
push)
  DIR=$3; CLI=$(get client_pub)
  ssh $K ubuntu@$CLI 'mkdir -p ~/bins ~/res' < /dev/null
  for b in $(ls "$DIR"); do ssh $K ubuntu@$CLI "mkdir -p ~/bins/$b" < /dev/null; scp -q $K "$DIR/$b/tikv-server" ubuntu@$CLI:bins/$b/; done
  scp -q $K "$HERE/cluster.py" ubuntu@$CLI:cluster.py
  ssh $K ubuntu@$CLI 'sha256sum ~/bins/*/tikv-server' < /dev/null
  ;;
down)
  IDS="$(get tikv) $(get tidb) $(get client)"
  $A ec2 terminate-instances --instance-ids $IDS --query 'TerminatingInstances[].CurrentState.Name' --output text
  $A ec2 wait instance-terminated --instance-ids $IDS
  [ -n "$(get pg)" ] && $A ec2 delete-placement-group --group-name "$(get pg)"
  $A ec2 delete-security-group --group-id "$(get sg)"
  echo "down: instances terminated, placement group and security group deleted"
  ;;
*) echo "usage: $0 up|push|down STATE [DIR]"; exit 2 ;;
esac
