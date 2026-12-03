# TLB assertions 0–5: read-report guards and a checked local edge contract

The six original assertions remain unproved. This audit proves a local
transition of actual generated nodes, register drivers, and register fitting;
it does not report a complete successful NutCore trace or an original-endpoint
counterexample.

The current model prefix hash is
`63a3b29b066b1facaec134996ccefec3150922de3913c5265893710b3f41f3b4`.
The original families are:

| TLB | read.valid | saved read.addr = saved request.addr | saved read.data = saved response.rdata |
|---|---:|---:|---:|
| DTLB | 2 | 1 | 0 |
| ITLB | 5 | 4 | 3 |

All arise from `EmbeddedTLB.scala:277–280`. Their enable is the previous
`io.mem.resp.fire`, masked by current reset. The read-report assignments at
lines 306–310 are nested under `state == s_memReadResp`. Other states use the
checker-source's default false/zero read report. In contrast, line 395 sets
`io.mem.resp.ready := true.B` in every state. Thus accepting a response outside
`s_memReadResp` is not excluded by local RTL.

This matters for more than unconstrained unsolicited bus traffic: line 392–394
can issue a PTE write in `s_write_pte`, and lines 373–377 move to `s_wait_resp`
after that request fires. A write acknowledgment in `s_wait_resp` would count
as `resp.fire` but is not recorded as a read. This is a concrete source-guided
candidate path. Reachability and cache/arbiter acknowledgment routing are not
yet proved for the complete core, so it is not called a confirmed core bug here.

## Checked actual DTLB transition

`TLBReadContract.v` selects 11 real Snode statements that compute response fire
and read.valid. The exact selected positions are in
`verification/reports/tlb-read-contract.json`. The local state is
`s_wait_resp = 4`, response valid and ready are true, reset is false, and clock
is true. All frontier types match their declared widths (including Fclock).
The selected node equations are checked at the final local store, for arbitrary
symbolic choices, phase and instance path.

The two actual RegNext drivers are:

```
stmt60766: REG4227 <= mux(reset3623, 0, fire4282)
stmt60767: REG1_4281 <= mux(reset3623, 0, read_valid4280)
```

The corresponding actual Sreg declarations are statements 59911 and 59912.
The following closed theorems execute the tool's real functions on this exact
local projection:

- `tlb_read_wait_response_register_transition`: `register_drives` produces
  REG4227=true and REG1_4281=false.
- `tlb_read_wait_response_register_fit`: `reset_and_fit` on the actual Sreg
  declarations preserves those bit values.
- `tlb_read_wait_response_next_values`: the fitted next values are (true,false).
- `tlb_read_after_wait_response_checker_fails`: evaluating actual checker nodes
  59913–59915 over those register values makes original assertion 2's actual
  enable true and actual predicate false.
- `tlb_read_accepting_read_phase_register_transition`: the same real node and
  register-driver evaluation in `s_memReadResp = 2` produces (true,true), so the
  failure is specifically the state/response classification boundary.

`tlb_read_counter_satisfies_every_actual_node_equation` and the actual-AST slice
certificate are also closed. These are projected transition contracts; no
claim is made that omitted full-core node/register equations or upstream
response routing hold on this witness.

## Complete-model conditional failure theorem

The local projection has been connected to complete evaluator calls; the
result is still conditional on an event, not an existence claim.

`TLBTwoCycleFailure.tlb2_two_actual_cycles_fail` has these exact premises:

1. A complete non-resetting `eval_module` call for the actual generated NutCore
   succeeds, with arbitrary prior circuit state, first sample and first phase.
2. A second complete non-resetting call succeeds using the first call's full
   output state as its previous circuit state. The choices function is shared.
3. The first output has an actual root state satisfying all four event fields:
   TLB state 4298 is 4, response ready 3644 is true, response valid 3607 is true,
   and reset 3623 is false.
4. The second output has an actual root state with reset 3623 false.

Its conclusion is the negation of the **original generated property**
`lo_assert_dtlb_tlbExec_assert_2 choices second_phase second_states`.
It does not conclude the negation of a substitute Boolean or a locally rewritten
assertion. The original all-instances/root wrapper and canonical enable
semantics are included.

The concrete complete-model adapters are:

- `ActualTLBRegisterProjection`: full `register_drives` success, actual source
  positions 60766/60767, and checked no-later-driver certificates give each raw
  register value from its actual RHS. The generic underlying proof permits
  arbitrary prefix writes and adds no bus assumption.
- `ActualTLBResetProjection`: full `reset_and_fit` success on actual declarations
  59911/59912 gives fit(UInt1,raw value), with checked no-other-declaration
  certificates.
- `ActualTLBReadCycle`: a real successful `eval_module` exposes one common
  actual snapshot, current store, final type environment, raw register pass and
  fitted next-register pass.
- `ActualTLBTypes`: the state/response/reset/register field types follow from
  their actual initial declarations and type preservation by successful settle.
- `TLBReadCone`: actual local node equations over an arbitrary live store prove
  that the event yields fire=true and read.valid=false; this is not restricted
  to the finite local countermodel.
- `ActualTLBNonReadCycle`: the actual event in a complete successful evaluation
  therefore gives next REG4227=true and next REG1_4281=false.
- `ActualTLBRegisterCarry`: actual `initialize_regs` with a real previous root
  holds its `next_registers`; the real successful settle preserves these
  register entries. Hence the next evaluation's current pair is (true,false).
- `TLBAssertion2Types`: canonical register 4227 and reset-enable gate 4231 are
  UInt1. The proof does not assume equality of runtime and canonical type maps.
- `ActualTLBFailureCycle` / `TLBAssertion2Failure`: the actual next checker nodes
  give predicate=false and enable=true, including the original root wrapper.

All these adapters compile without added axioms. The complete-model step and
carry contracts are not just executions of a selected statement sublist.

## Remaining reachability and original-theorem obligations

No complete `generated_lo_run` counterexample has been supplied. The first
call's prior state in the conditional theorem is arbitrary. In particular,
there is no proof here that it arises from the actual resetting evaluation
and a successful legal prefix. There is also no supplied input sequence
satisfying `lo_assumptions_along` and reaching the four-field event, followed
by a non-reset second cycle. To refute the generated safety theorem one must
establish those conditions on a complete generated run, with its actual
observation phase and original trace assumptions.

Alternatively, a safety proof would have to establish from actual history that
the event cannot occur in the permitted trace domain. That could depend on
which MMU/PTE-write states and responses are reachable under the actual ISA and
privilege restrictions. No invariant excluding the event is assumed here.
No predictor accuracy, total bus protocol, memory stability, or MMU-disable
assumption was added.

The source-guided PTE write acknowledgment path is a candidate for reaching the
event; its full PTW/cache/arbiter execution remains to be proved or witnessed.
No original assertion admission, including 2, was replaced by these conditional
results. Assertions 0,1,3,4,5 are not proved or refuted by this theorem.

## Validation

The per-module `verification/reports/tlb*-compile.log` files record coqc and
`Print Assumptions`; the completed exported contracts are Closed under the
global context. Recursive `coqchk NutProof.TLBTwoCycleFailure` completed with observed exit 0.
The persistent result, command, timestamps and source hashes are in
`verification/reports/tlb-two-cycle-kernel-result.json`. This validates the
conditional theorem and its dependency closure, not event reachability.

`verification/scripts/tlb-read-contract.py` reproduces the local certificate
from the current model and IBF-local proof template. All static source slices
and type/driver/declaration certificates are checked in Coq; Python diagnostics
are not proof assumptions.
