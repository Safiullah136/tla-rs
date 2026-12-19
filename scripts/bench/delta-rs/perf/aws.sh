#!/usr/bin/env bash
# [DL5] The AWS setup of the delta-rs measurements (docs/ghost-log/delta-rs/perf.md §5): one c6id.4xlarge (Ubuntu
# 24.04, its NVMe as the local file system) and one S3 bucket in the same region, both tagged Project=dlperf.
#   aws.sh up STATE     create the security group (ssh from this machine), the bucket and the instance; STATE records ids
#   aws.sh creds STATE  temporary credentials for the bucket (sts get-session-token), as env lines for the instance
#   aws.sh down STATE   terminate the instance, delete the security group, empty and delete the bucket
# Environment: AWS (default: ~/.local/bin/aws), PROFILE (orperf), REGION (us-east-1), KEY (swiftpaxos), TYPE,
# NO_S3=1 (no bucket: the IAM user ReFlex-exp has no S3 permissions as of 2026-11-04).
set -euo pipefail
AWS="${AWS:-$HOME/.local/bin/aws}"; PROFILE="${PROFILE:-orperf}"; REGION="${REGION:-us-east-1}"
KEY="${KEY:-swiftpaxos}"; TYPE="${TYPE:-c6id.4xlarge}"
a() { "$AWS" --profile "$PROFILE" --region "$REGION" "$@"; }
cmd="$1"; STATE="$2"
case "$cmd" in
up)
  [ -e "$STATE" ] && { echo "state exists: $STATE"; exit 1; }
  ip=$(curl -s https://checkip.amazonaws.com)
  vpc=$(a ec2 describe-vpcs --filters Name=isDefault,Values=true --query 'Vpcs[0].VpcId' --output text)
  sg=$(a ec2 create-security-group --group-name dlperf-sg --description "delta-rs perf (DL5)" --vpc-id "$vpc" \
    --tag-specifications 'ResourceType=security-group,Tags=[{Key=Project,Value=dlperf}]' --query GroupId --output text)
  echo "sg=$sg" >> "$STATE"
  a ec2 authorize-security-group-ingress --group-id "$sg" --protocol tcp --port 22 --cidr "$ip/32" > /dev/null
  if [ -z "${NO_S3:-}" ]; then
    bucket="dlperf-$(date +%s)-$RANDOM"
    a s3api create-bucket --bucket "$bucket" > /dev/null
    a s3api put-bucket-tagging --bucket "$bucket" --tagging 'TagSet=[{Key=Project,Value=dlperf}]'
    echo "bucket=$bucket" >> "$STATE"
  fi
  # the newest Ubuntu 24.04 image of Canonical (099720109477); ssm:GetParameter is denied to ReFlex-exp
  ami=$(a ec2 describe-images --owners 099720109477 \
    --filters 'Name=name,Values=ubuntu/images/hvm-ssd-gp3/ubuntu-noble-24.04-amd64-server-*' Name=state,Values=available \
    --query 'sort_by(Images, &CreationDate)[-1].ImageId' --output text)
  id=$(a ec2 run-instances --image-id "$ami" --instance-type "$TYPE" --key-name "$KEY" --security-group-ids "$sg" \
    --block-device-mappings 'DeviceName=/dev/sda1,Ebs={VolumeSize=40,VolumeType=gp3,DeleteOnTermination=true}' \
    --tag-specifications 'ResourceType=instance,Tags=[{Key=Project,Value=dlperf},{Key=Name,Value=dlperf}]' \
    --query 'Instances[0].InstanceId' --output text)
  echo "id=$id" >> "$STATE"; echo "ami=$ami" >> "$STATE"
  a ec2 wait instance-running --instance-ids "$id"
  pub=$(a ec2 describe-instances --instance-ids "$id" --query 'Reservations[0].Instances[0].PublicIpAddress' --output text)
  az=$(a ec2 describe-instances --instance-ids "$id" --query 'Reservations[0].Instances[0].Placement.AvailabilityZone' --output text)
  echo "ip=$pub" >> "$STATE"; echo "az=$az" >> "$STATE"
  cat "$STATE"
  ;;
creds)
  a sts get-session-token --duration-seconds 43200 --query Credentials --output json | python3 -c '
import json, sys; c = json.load(sys.stdin)
print("export AWS_ACCESS_KEY_ID=%s\nexport AWS_SECRET_ACCESS_KEY=%s\nexport AWS_SESSION_TOKEN=%s" % (c["AccessKeyId"], c["SecretAccessKey"], c["SessionToken"]))'
  echo "export AWS_REGION=$REGION"
  ;;
down)
  . "$STATE"
  if [ -n "${id:-}" ]; then a ec2 terminate-instances --instance-ids "$id" > /dev/null; a ec2 wait instance-terminated --instance-ids "$id"; fi
  if [ -n "${bucket:-}" ]; then a s3 rm "s3://$bucket" --recursive --quiet; a s3api delete-bucket --bucket "$bucket"; fi
  if [ -n "${sg:-}" ]; then a ec2 delete-security-group --group-id "$sg"; fi
  echo "down: ${id:-} ${bucket:-} ${sg:-}"
  ;;
esac
