# Canonical inactive self-reset initialization

Tool baseline: `firrtl2coq` branch `lyc-fix-prop`, commit `13b46e1`.

## Failure

A lowered unreset register can be represented as:

```firrtl
reg r : UInt<8>, clock with :
  reset => (UInt<1>(0), r)
```

Before this patch, `LoCircuit.initialize_regs` requires the reset value `r` to
be ready in the input-only type environment even though reset is statically
inactive. Since `r` is not an external input, initialization fails and
`run_circuit` returns `None`. This prevents genuine executions; implications
conditioned on successful execution could otherwise hide the unsupported model.

## Repair and scope

`initialization_reset` recognizes only the exact canonical declaration
`Rst (Econst (Fuint 1) [false]) (Eref register_id)` and treats it as `NRst`
during initialization. Initial values therefore use the existing zero policy;
later cycle initialization uses the held next-register value. No reset value is
read for this canonical inactive declaration.

All other reset declarations retain the existing policy, including forced
initialization to a constant reset value even when its condition is false.
Active reset expressions, clock behavior, register commit, and normal edge reset
evaluation are unchanged. This deliberately avoids silently changing the
existing tests' `Rst(false, constant)` initialization convention.

## Evidence

`src/TestLoInactiveReset.v` contains a general initialization-equivalence theorem
for arbitrary environments/stores and an active-reset preservation theorem.
Executable `run_circuit` regressions check an empty trace initializes to zero,
the first observation is zero, the first next state is the supplied input, and
the second observation holds the preceding input. Each uses checked Coq proof
terms (`Qed`), without admissions or additional axioms.

Local validation (Coq 8.20.1):

```sh
coqc -w -all -Q lib/simplssrlib simplssrlib -Q lib/nbits nbits -R src firrtl src/LoCircuit.v
coqc -w -all -Q lib/simplssrlib simplssrlib -Q lib/nbits nbits -R src firrtl src/TestLoInactiveReset.v
coqc -w -all -Q lib/simplssrlib simplssrlib -Q lib/nbits nbits -R src firrtl src/LoVerification.v
```

All three commands exited successfully. `Print Assumptions` for the two general
lemmas reported `Closed under the global context`. Recursive kernel checking also exited 0:

```sh
coqchk -silent -Q lib/simplssrlib simplssrlib -Q lib/nbits nbits -R src firrtl firrtl.TestLoInactiveReset
```

Checked source SHA-256 identities:

- `src/LoCircuit.v`: `64491493727791521d399d010b6e5ac7b79536690d95f9f23060baced6b861f3`
- `src/TestLoInactiveReset.v`: `a1d129570750fbbe8c60e2b9c41901bdbe8a6169187add550fb6417632bb4e3e`

This validates this tool regression and its dependency closure, not the NutShell
assertions or the existence of a successful full NutShell execution.
