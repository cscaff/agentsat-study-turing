#!/bin/bash
# tools/make_queue.sh QUEUEFILE: the 60 in-capacity alpha instances (skips the 10 over capacity).
ls /srv/instances | sed 's/\.cnf\.xz$//' | grep -vE 'MRB0-(129|131|159|160|169|171|180|181|207|208)$' | tr '\n' ' ' > "$1"
: > "$1.checks"; wc -w < "$1"
