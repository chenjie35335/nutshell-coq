#!/bin/sh
# Keep proof builds on the independently installed home-directory toolchain.
set -eu
if [ "$#" -eq 0 ]; then
    echo "usage: sh verification/scripts/with-proof-env.sh COMMAND [ARG ...]" >&2
    exit 2
fi
unset COQLIB COQPATH OCAMLLIB OCAMLPATH CAML_LD_LIBRARY_PATH
exec opam exec --root=/home/chensj/.opam --switch=nutshell-proof -- "$@"
