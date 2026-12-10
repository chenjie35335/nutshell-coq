# Isolated memory-clock kernel check

Coq 8.20.1. The root tool was not modified. This is recursive coqchk, with no -norec, -admit, or -norec-admit flags.

Command from repository root:

```sh
sh verification/scripts/with-proof-env.sh coqchk -silent \
  -Q verification/build/firrtl2coq-memory-clock '' \
  -Q verification/build/firrtl2coq-memory-clock/lib/simplssrlib simplssrlib \
  -Q verification/build/firrtl2coq-memory-clock/lib/nbits nbits \
  -R verification/build/firrtl2coq-memory-clock/src firrtl \
  MemoryClockRegression
```

All project mappings point into the isolated copy. The initial broad empty mapping is followed by the specific dependency mappings; resulting remapping warnings are expected. Standard Coq and mathcomp dependencies come from the home opam switch. A preliminary attempt with the new MemoryClockIsolated logical prefix exited 1 because the existing .vo contains library MemoryClockRegression; it made no successful checking claim.

Final exit code: **0**. Recursive checking completed successfully.
Log: /tmp/memory-clock-isolated-coqchk.log.

SHA256:

```
03027938605be586176a090132950c61086fe50e2427f9dd427a57cb8161387b  verification/build/firrtl2coq-memory-clock/src/LoCircuit.v
a3c151e60e202d3b5e4720537cb56b0ce7ce7ecb65deb97a9bc3a1e83985c7e0  verification/build/firrtl2coq-memory-clock/src/LoCircuit.vo
614f031c9dc8e12dca737057e06c2125b81c2eae7b6290fd763eb28fe805f41d  verification/build/firrtl2coq-memory-clock/MemoryClockRegression.v
65ceeac9316fb33f6a32a5185884289a366961c1a383da1ec126ea27875db2ae  verification/build/firrtl2coq-memory-clock/MemoryClockRegression.vo
beaab4fa43be6ad3ab10a9a4ac77279501a5f5c852310de2098e1c306cd09a17  /home/chensj/.opam/nutshell-proof/bin/coqchk
e3551372b3f1cbfbccf1be81a2dc1a2b46fe3443c8c473c46def467a0011ed4c  /home/chensj/.opam/nutshell-proof/bin/coqc
01b18627a8d3d6db0846013795aacf7c302e410aca763d4e9439c1e5bc1d89e8  verification/scripts/with-proof-env.sh
```

Checker log SHA256: `7d95b9c23a102110e3ee95fbd3abbc002e6ec34e195aa5c8ed96f7a14a07a213`.
