# Assertion 31: mtval truncation candidate

Status: local generated-AST evidence; not a reachable counterexample. Original
assertion 31 remains admitted. No generated statement was changed.

The checker predicate 8678 at statement 55570 compares DUT 8503 with reference
8981. DUT statements 19812–19817 take address 41453 through 43615, retain bits
38:0, and sign-extend to 43597. `MtvalTruncationCone.v` proves the actual slice,
its one-input frontier, and the value: address `0x0000200000000001` becomes 1.
It also proves that the actual mtval register driver (statement 21452, register
41881) selects 1 under explicit local misalignment/no-override/no-reset inputs.
These inputs have not been shown jointly reachable.

The source candidate is a machine-mode misaligned load after
`addi t0,x0,1; slli t0,t0,45; addi t0,t0,1; ld a0,0(t0)`.
Source inspection suggests the reference uses the full memory address whereas
DUT CSR.scala truncates it. This still requires a generated reference-cone
certificate, exception priority and translation analysis, and a legal input
history reaching matching checker observations.

DUT observation is delayed: 41881 -> 41882 -> 42015 -> 41644 -> 8237 ->
7727 -> 7728 -> 8502 -> 8503. A local next-register calculation does not prove
that the required register edges occur in a successful full execution.
