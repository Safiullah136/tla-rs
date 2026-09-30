#!/bin/bash
# usage: shape.sh <label> <paths...>   (paths relative to cwd); prints cloc code lines (tests stripped) + shape counts
L=$1; shift; T=$(mktemp -d); python3 $(dirname $0)/strip.py $T "$@"
code=$(cloc --quiet --csv $T 2>/dev/null | awk -F, '$2=="Rust"{print $5}'); nf=$(ls $T | wc -l)
c(){ cat $T/* 2>/dev/null | grep -E -c -- "$1"; }
echo "$L files=$nf code=$code asyncfn=$(c 'async fn') await=$(c '\.await') tokio=$(c 'tokio::') unsafe=$(c '\bunsafe\b') atomic=$(c 'Atomic[A-Z][a-z]|Ordering::(SeqCst|Relaxed|Acquire|Release|AcqRel)') mutex=$(c 'Mutex|RwLock') arc=$(c 'Arc<') unwrap=$(c '\.unwrap\(\)') expect=$(c '\.expect\(') panic=$(c 'panic!|unreachable!|assert!') todo=$(c 'TODO|FIXME|XXX')"
rm -rf $T
