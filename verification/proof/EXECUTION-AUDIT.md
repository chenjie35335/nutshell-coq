# Executability audit of the flattened NutCore model

Status: read-only structural/source audit. No full Coq evaluation returning
`Some execution` has been obtained by this audit. Failure of a runner must not
be used to discharge assertion implications vacuously. A successful structural
check is likewise not a proof that a complete cycle executes successfully.

## Artifact identities

The measurements below apply to the following snapshot:

| File | SHA-256 |
| --- | --- |
| verification/NutCore.lo.fir | ac23d0318dfe18b745615b77f404d088c42a2b43548bb1c864ea1620a4db6b79 |
| verification/firrtl2coq/src/LoCircuit.v | 64491493727791521d399d010b6e5ac7b79536690d95f9f23060baced6b861f3 |
| verification/firrtl2coq/src/LoVerification.v | d1a53b011be41f4f74063bd88f33e95b4edc9ce8b8c91affc43c4d3c6d5fe6dc |

The model is now a **single** flattened NutCore module. Earlier counts from the
intermediate export with retained original modules do not apply to this file.
The tool files may subsequently change; remeasure before treating this as a
current certificate.

## Measured structure

A read-only Python scan of the explicit low-FIRRTL constructs found:

| Construct | Count |
| --- | ---: |
| Top input ports | 35 |
| Top output ports | 33 |
| Wire declarations | 2,732 |
| Register declarations | 2,146 |
| Node declarations | 54,036 |
| Connections | 4,862 |
| Invalid sinks | 169 |
| Memory declarations | 15 |
| validif expression occurrences | 402 |
| Assert commands | 101 |
| Assume commands | 1 |
| Print commands (not circuit-state statements emitted by coqgen_lo) | 273 |

All 169 invalid sinks are non-register sinks. All explicit ground declarations
are positive-width UInt/SInt or supported clock/reset forms. There are no
instances, extmodules, whens or stops in the selected flat module.

## Initialization: no remaining reset-alias failure was found

`LoCircuit.eval_module` builds `input_te` from input ports only, then calls
`initialize_regs ss ... input_te`. In general that is too early to evaluate
reset conditions/values that use internal aliases. **This particular flattened
artifact does not exercise that general limitation after the inactive-self
reset fix.**

Every one of the 2,146 register declarations has exactly this lowered form:

```firrtl
reg r : UInt<W>, clock_alias with :
  reset => (UInt<1>("h0"), r)
```

The first declaration is at low-FIRRTL lines 299-300:

```firrtl
reg frontend_ifu_bp1_btb_regs_0_0 : UInt<73>, frontend_ifu_bp1_btb_clock with :
  reset => (UInt<1>("h0"), frontend_ifu_bp1_btb_regs_0_0)
```

Counts before/after `initialization_reset` normalization:

| Reset property | Count |
| --- | ---: |
| Conditions that are literal UInt1 false | 2,146 |
| Self-reference reset values (not input/constant) | 2,146 |
| Exact false-condition/self-value matches normalized to NRst | 2,146 |
| Remaining active reset declarations | 0 |
| Remaining non-input/constant reset conditions | 0 |
| Remaining non-input/constant reset values | 0 |

Before the fix, the first register's reset value reference is absent from
`input_te`; `ready e (keys input_te)` is false, although the condition is
constant false. Both readiness tests were evaluated eagerly. After the fix,
`initialization_reset` returns NRst and bypasses those tests. On the initial
call this initializes the register to zero; on subsequent calls it loads the
previous next_registers value. Thus there is **no first remaining reset-alias
failure** to report in this artifact.

The real reset logic remains in ordinary register next-state mux connections,
for example `frontend_ifu_bp1_btb_regs_0_0 <= mux(..._reset, ..., ...)` at
line 4461. This is not the declaration reset field used by initialize_regs.
Its dependencies are evaluated later in the settle/edge phase.

### Clock aliases

1,918 register clock references are internal aliases and 228 are the top input
`clock`. For the first register the alias chain is:

- line 10007: frontend_ifu_bp1_btb_clock <= frontend_ifu_bp1_clock
- line 10714: frontend_ifu_bp1_clock <= frontend_ifu_clock
- line 16893: frontend_ifu_clock <= frontend_clock
- line 66140: frontend_clock <= clock

These internal clock IDs are not initial inputs/known registers. That does not
itself fail initialize_regs: it does not inspect register clocks. The clock
value is checked later by reset_and_fit, after settling the alias connections.
The topological scan found no unresolved aliases, but proving clock=true at
the actual edge remains a generated-semantics obligation.

## Pre-initialization guards and the first actual rejection

The eval_module guard checks explicit ports, `all supported ss`, declaration
uniqueness, driver uniqueness and valid_sample before initialization.

### Uniqueness: no duplicate counterexample found

Including memory synthetic IDs and their port fields, the scanner reconstructed
59,132 declaration IDs, all unique. It reconstructed 59,082 driver IDs, all
unique: 54,036 node drivers, 4,862 connections, 169 invalid sinks and 15 memory
reader-data drivers. Ports/ordinary declarations were included in the same
namespace check used by LoCircuit. There was no negative evidence for either
uniq condition in the input text; this is not a kernel-certified evaluation of
the generated Coq lists.

### Supported memory mode: definite current guard failure

All 15 memories have depth=2, read-latency=0, write-latency=1 and
read-under-write=undefined. Ten store UInt64 words and five store UInt7 words.
Each has one reader and one writer. These are the RAM fields of the three PTW
queues and the load/store queues.

The first is at low-FIRRTL lines 55699-55706:

```firrtl
mem backend_wbu_checker_TLBLoadQueue_0_queue_q_ram_addr :
  data-type => UInt<64>
  depth => 2
  read-latency => 0
  write-latency => 1
  reader => io_deq_bits_MPORT
  writer => MPORT
  read-under-write => undefined
```

At the audited tool hash, LoCircuit.supported accepts a memory only when its
read_write constructor is `old`. Therefore this memory yields false, as do the
other 14, and `all supported ss` is false. **This is the earliest actual
input-independent rejection**, before initialize_regs or any invalid action.
It is a supported-subset mismatch, not evidence that a NutShell assertion holds.

## Is read-latency-zero undefined RUW safe to admit?

**Yes, for read-under-write behavior alone at the existing pre-edge observation
boundary.** A narrow extension accepting read_latency=0 with RUW=undefined can
retain existing combinational read behavior while continuing to reject
read_latency=1 with RUW=undefined. No memory AST flag needs to be rewritten.

Evidence:

- The official [FIRRTL specification, Read Under Write Behavior](https://raw.githubusercontent.com/chipsalliance/firrtl-spec/main/spec.md)
  defines collision activity by latency and explicitly excludes combinational
  reads from it. Combinational reads select the currently stored value.
- The official [FIRRTL 1.6.x UndefinedMemoryBehaviorPass](https://raw.githubusercontent.com/chipsalliance/firrtl/1.6.x/src/main/scala/firrtl/backends/experimental/smt/random/UndefinedMemoryBehaviorPass.scala)
  computes undefined read/write conflicts only when readLatency equals
  writeLatency and RUW is Undefined (line 113 of the inspected official file).
  The local 1.6-SNAPSHOT source jar has the same condition at line 125:
  `/home/stormy/.ivy2/local/cn.ac.ios.tis/firrtl_2.13/1.6-SNAPSHOT/srcs/firrtl_2.13-sources.jar`.
- LoCircuit.load_reads reads the current oldmem during combinational settle.
  edge_memories then computes writes into next_memories from the settled
  snapshot. The next sample reads that committed memory. There is no forwarding
  of pending edge writes into the pre-edge observation, and no zero-latency
  read output queued in next_reads.

This corrects the initially overbroad warning that these 15 undefined RUW flags
necessarily require arbitrary collision data. That is required for synchronous
undefined collision semantics, not for the observed 0-read/1-write memories.

Other undefined-memory cases remain separate. LoCircuit returns fixed zero for
disabled combinational reads; the specification permits undefined data there.
For this exact model, **all 15 reader enable fields are hardwired UInt1 true**
(lines 55773-55775, 55908-55910, 56043-56045, 56178-56180, 56313-56315).
All depths are powers of two, with one-bit addresses, and all memories have a
single writer. These facts avoid the obvious disabled-read, out-of-range and
multiwriter cases for this target only after their type/value invariants are
proved. They do not justify general unrestricted memory support.

A focused regression should show a same-address combinational read observes
old current memory before the edge and the newly committed memory next cycle;
its synchronous-undefined counterpart must still be rejected. Keep the narrow
acceptance condition explicit in the tool's supported subset and documentation.

## Later execution blockers and topology evidence

After the memory guard is addressed, the legacy evaluator still rejects the
169 Sinvalid actions. The first textual invalid is at line 10675:

```firrtl
frontend_ifu_io_out_bits_redirect_target is invalid
```

Its sink is declared UInt39; its action has no expression references, so
`action_ready` is true. It is not a register and is retained by pending.
choose_action will eventually select it and the legacy Sinvalid action returns
None. This is the first invalid chosen by an optimistic replay of the same
source-order dependency scheduler (zero-based selection index 6028), not the
first executed guard failure in the current unmodified runner.

For diagnosis only, a Python dependency replay treated each invalid as a
successful independent source and accepted the actual asynchronous memories.
Starting with 35 input IDs plus 2,146 register IDs (2,181 known IDs), it scheduled
all 56,936 non-register actions: 54,036 nodes, 2,716 non-register connections,
169 invalid actions and 15 memory reads. No unresolved dependency remained.
The final known set contained 59,117 IDs (declarations except the 15 memory
container IDs). This is evidence against an obvious combinational dependency
cycle in the explicit flat netlist; it is **not** successful typed evaluation,
not a memory/clock correctness theorem, and not a Coq execution witness.

All 402 validif occurrences also require symbolic-invalid treatment: legacy
LoFirrtl evaluation returns empty bits on false condition, and subsequent fit
usually fixes them to zero. See INVALID-SEMANTICS-PLAN.md for the proposed
universal-choice API; admitting Sinvalid alone does not fix validif semantics.

## Required completion evidence

1. Kernel-checked supported/uniqueness/width certificates for the actual generated
   model and chosen tool revision.
2. A real successful initial/normal execution witness, with legal samples and
   phase-correct symbolic choices, rather than a premise assumed successful.
3. Faithful formal invalid handling and narrowly justified asynchronous memory
   mode support; no fixed-zero replacement of arbitrary invalid sources.
4. Generated original assertion proofs and an explicit record of counterexamples
   or incomplete adapters. No global completion claim based on run=None.
