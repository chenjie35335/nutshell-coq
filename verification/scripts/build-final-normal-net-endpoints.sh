#!/bin/sh
# Fresh source-only rebuild. All Coq commands use the pinned home toolchain.
set -eu
script_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
exec sh "$script_dir/with-proof-env.sh" python3 "$script_dir/build-final-normal-net-endpoints.py" "$@"
