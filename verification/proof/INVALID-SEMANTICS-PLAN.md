# Plan: explicit symbolic invalid values for LoCircuit

Status: design/source audit only. This file does not change the tool, generated
model or the meaning of the existing deterministic simulation entry points.
No `None` execution is accepted as an assertion proof. The NutShell model has
actual invalid sinks; a successful formal execution must be available before
any implication over successful runs can be advertised as useful verification.

## Confirmed current behavior

Sources below are in `verification/firrtl2coq/src/`.

- `LoCircuit.v:131` lists Sinvalid as supported, `drivers` counts its sink,
  and `action_ready` considers it ready. Nevertheless the non-register action
  at `:321` returns None. Thus this is a misleading support classification.
- `pending` at `:192-196` removes a Sinvalid targeting a register from the
  combinational worklist; `register_drives` at `:266-273` then returns None
  for exactly that register invalidation. Fixing only settle does not fix
  invalid register next-state drivers.
- `value` at `:119` delegates to legacy `LoFirrtl.eval_fexpr`.
  `Firrtl_with_implicit_widths.v:1609-1613` evaluates false Evalidif to `[]`.
  Node/connection actions at `LoCircuit.v:316-320` apply `fit`, so the empty
  bits become a fixed all-zero value at ordinary nonzero widths. Register
  connections are eventually fitted by `reset_and_fit` as well. Consequently
  false Evalidif already executes but loses nondeterminism.
- Legacy eval also evaluates both mux alternatives and the Evalidif payload;
  `ready/refs` conservatively require all these references. Merely using a
  false branch does not waive dependency support or combinational-cycle checks.
- The present state boundary is pre-edge `current_values` and edge-scheduled
  `next_registers`, committed at the next input sample. The initial call has
  `resetting=true`, then execute_samples runs the real input samples. It
  forces declared reset values and zero-initializes NRst registers and memory.
  This initialization policy must remain explicitly documented; adding invalid
  choice does not prove it equivalent to all arbitrary hardware power-up states.
- `LoVerification.expr_true` currently calls deterministic `C.value` on a
  reconstituted complete type environment. `assumptions_along` reruns the
  deterministic runner on each nonempty prefix. Both need formal counterparts;
  otherwise formal-run and checked properties would use different semantics.

## Minimal additional interface

Keep existing `value`, `initialize_regs`, `register_drives`, `eval_module`,
`execute_samples`, `run_circuit`, `expr_true` and `assumptions_along` unchanged.
Add explicit formal variants, sharing pure arithmetic, memory and lookup
helpers rather than editing legacy behavior in place.

A suitable typed interface is (schematic Coq, names are a proposal):

```coq
Inductive formal_phase := Initial | Cycle (n : nat).
Inductive invalid_kind := InvalidSink | FalseValidIf.
Inductive expr_root :=
| NodeBody (v : VarOrder.T)
| ConnectionBody (v : VarOrder.T)
| RegisterResetCondition (v : VarOrder.T)
| RegisterResetValue (v : VarOrder.T)
| PropertyEnable (property_id : nat)
| PropertyPredicate (property_id : nat).
Record invalid_site := {
  site_kind : invalid_kind;
  site_sink : VarOrder.T;       (* actual sink, where applicable *)
  site_root : expr_root;
  site_children : seq nat     (* structural path to an expression occurrence *)
}.
Definition symbolic_bits (t : fgtyp) :=
  { b : bits | size b = sizeof_fgtyp t }.
Definition invalid_choices :=
  formal_phase -> LoCircuit.path -> invalid_site ->
  forall t : fgtyp, symbolic_bits t.
```

An invalid-sink site does not require an expression root; a cleaner final
implementation can use a sum of `SinkSite v` and `ValidIfSite root children`
instead of a record with unused fields. The essential requirement is tagged,
collision-free identity, not this particular syntax.

The type parameter is the resolved sink type for Sinvalid and the payload's
resolved ground type for Evalidif. Use actual `TE.find` for sink type lookup;
missing type information must return None, not silently invent UInt1. Keep
`explicit t` as the supported-type restriction. The interface covers UInt,
SInt, Clock and AsyncReset only to the extent the existing LoCircuit accepts
them; it must not imply support for aggregate or implicit-width types.

An equivalent implementation can accept arbitrary `N` per choice and convert
with `from_N width`; then prove both exact width and surjectivity onto all
width-correct bit vectors. This avoids a well-formed-choices premise and cannot
hide an assertion failure by refusing an inconvenient choice. Do not accept a
raw bits function and silently filter out many legal choices by size checks.

### Stability and independence

- Each named source may vary between phases/cycles and instance paths.
- Two instances of the same module must receive independent choices.
- Distinct sinks, false-validif occurrences, assertion enable/predicate
  occurrences and reset-expression roots must have disjoint source identities.
- Repeated evaluation of the *same* site during a cycle must select the same
  bits; a topological schedule or recursive traversal may not allocate fresh
  values each time it happens to visit that site.
- Keys are structural occurrence identities, not worklist-pop order. Derive
  expression child paths deterministically (e.g. condition 0, left/payload 1,
  right 2). Do not use a single destination ID for every nested validif.
- `Initial` is distinct from `Cycle 0`. Prefix reruns use the exact same Initial
  and Cycle 0..j-1 keys as the original full run. Shifting cycle indices by the
  prefix length would invalidate assumptions_along and prefix transport.
- No default-zero choice is used by formal theorems. A chosen-zero policy may
  be a concrete test fixture, not the quantified verification semantics.

## Necessary evaluation changes

1. Add `formal_value choices phase path root e store te` (or a local policy
   closure), recursively evaluating the existing explicit-width expression AST.
   Reuse `LoFirrtl.ebinop_op`, `eunop_op`, type functions and fit behavior.
   Do not reimplement arithmetic in a different bitvector library.
2. For false Evalidif, return the selected word at the *payload expression's*
   type and this occurrence's structural site. For true Evalidif, return the
   payload's ordinary result. An invalid UInt8 payload later assigned to a
   UInt16 sink first chooses 8 arbitrary bits and is then zero-extended;
   choosing 16 arbitrary bits at the outer sink would be too permissive.
3. Preserve selected-branch mux extension rules and signedness. Since expression
   evaluation is pure in LoCircuit's no-reader call, formal evaluation can be
   direct recursive bits evaluation, but must prove agreement with legacy
   evaluation on expressions without Evalidif. For validif-true expressions,
   agreement also requires that the evaluated payload has no active invalid
   subexpression. Evalidif-false deliberately need not agree with legacy zero.
4. Non-register Sinvalid action: resolve sink type, choose its site word,
   update only that sink in current store and mark it known. No dependencies
   exist for the invalid source. Keep duplicate-driver rejection unchanged.
5. Register Sinvalid: leave current register value untouched during settle,
   choose the new word in `formal_register_drives` for the edge phase, and let
   `formal_reset_and_fit` override with reset when required. The chosen word
   is not visible in current_values until the next cycle. `pending` and reg_ids
   retain their existing division of responsibilities.
6. Thread the same choices, phase and instance path through all expression uses:
   node and connection bodies, register next-state expressions, async reset
   evaluation in initialization, synchronous reset conditions/values at the
   edge, and reset-time expression evaluation. Use separate roots for reset
   condition/value and register drive to avoid aliasing false-validif sources.
7. Add `formal_eval_module` and `formal_execute_samples` with an explicit cycle
   counter. Recursive instance calls share the cycle index but extend the path.
   Finite worklist/fuel bounds and all structural/input checks remain enforced.
8. Add `run_circuit_with_choices c choices inputs`, retaining the same top,
   initialization policy and pre-edge observation boundary as run_circuit.
   A formal run still returns None for unsupported structure, bad clocks,
   unresolved references or other genuine execution failure. Such failure is
   diagnostic, not a proof of a checker property.

Clock/async-reset invalid sources can legitimately select false. Existing clock
checks may then reject the circuit for that choice. Do not universally quantify
choices only *after* assuming they force internal clocks high. If NutShell
invalidates an actual clock rather than only irrelevant ports, report that
support/scope issue separately and establish non-vacuous executions. At present
this plan does not broaden LoCircuit's rising-edge clock model.

## Necessary property and generator changes

Add formal versions of `expr_true`, `local_property`, `all_instances` and
`assumptions_along` that use the same choices, phase, path, actual module/type
environment and source-occurrence identities as formal execution.

For the normal generated case where enables/predicates are references to named
nodes, property evaluation reads the values already in `current_values`, and
must not draw a second symbolic word. If an emitted property expression itself
contains a validif, preserve its original AST occurrence as a property-root site;
do not reinterpret it as a new node's invalid source accidentally sharing a key
with a different property. Give assume properties the same unique identity rules
as assertions.

Prefix assumptions use the same choice function in every prefix. Require the
assumptions on every nonempty prefix state reached by that choice; a failed
prefix makes the premise false (as in the existing API), and separately prove
well-formed target runs are successful for the intended choices. Do not weaken
assumptions to hold only at the final state.

The generator must emit the *actual* selected formal runner and theorem shape:

```coq
forall choices inputs result,
  generated_lo_formal_run choices inputs = Some result ->
  lo_formal_assumptions_along choices inputs ->
  original_property choices inputs result.
```

The exact final-state phase is `Initial` for empty inputs and `Cycle (n-1)` for
nonempty inputs. Ideally the execution record exposes this observation phase,
or a proved helper derives it from cycles_executed; guessing n at property sites
would be an off-by-one bug. No choice existential, fixed-zero instantiation,
axiom, added assume or theorem over deterministic legacy run can substitute for
this universal statement.

Changing generated runner/theorem definitions must be implemented in the tool
and followed by full regeneration; it is not permitted as a manual edit to the
emitted Coq file. Once frozen, only original admission lines may be replaced by
proof invocations. Record this as a translator/semantics support fix with source
revision, patch, regression evidence and regenerated artifact hashes.

## Proof obligations for the new API

- Type/width: every chosen invalid word and each fitted sink has its declared
  width; true validif and invalid-free expressions preserve legacy arithmetic.
- Coverage: every legal width-correct value at each invalid site can be selected;
  no implicit choice validity predicate excludes a failure witness.
- Locality: an invalid update changes only its sink; independent source keys do
  not alias across instances or syntax occurrences.
- Timing: register invalidation affects next_registers only, obeys reset priority
  and becomes current at the following cycle. Register current values remain
  old during all same-cycle combinational evaluation.
- Prefix determinism: identical input/choice prefixes produce identical snapshots
  with identical phase labels. The final snapshot is the one evaluated by the
  generated property, including empty trace behavior.
- Conservative extension: circuits/expressions with no Sinvalid or Evalidif,
  using only supported types, have identical legacy/formal results. With
  Evalidif present, do not claim unrestricted equivalence to legacy behavior.
- Success/non-vacuity: small fixtures run successfully under differing choices,
  and the actual NutShell export must pass structural, initialization and
  scheduling diagnostics. A theorem with antecedent run=None does not satisfy
  the requested assertion-proof objective.

## Regression tests (kernel checked where propositional)

| Fixture | Required result |
| --- | --- |
| UInt8 invalid output | Choosing 0 and 255 yields distinct successful output states; forall choices the output has 8 bits. |
| SInt8 invalid output | Full 8-bit coverage, including negative encodings; signed fit to wider sinks is preserved. |
| Invalid source fanout | Two reads of the same invalid sink within a cycle agree. |
| Two invalid sinks | Can choose distinct values independently; equality assertion is refuted by an explicit choice. |
| Two instances | Same module-local sink IDs may select different values through different paths. |
| Two cycles | Same site can change between cycles; same phase is stable. |
| Two nested false validifs | Distinct structural occurrences do not accidentally share choices. |
| validif(false, UInt8) to UInt16 | Arbitrary low 8 bits, high 8 bits zero; not unrestricted UInt16. |
| validif(true, e) | Returns ordinary e; does not sample the outer invalid site. |
| validif under mux/primitive | No legacy-empty-to-zero collapse; widths and signed extension match typing. |
| Register Sinvalid, no active reset | Current value is held in observation, chosen value is next and appears at following cycle. |
| Register Sinvalid with reset | Declared active reset overrides choice; inactive reset permits choice. |
| validif in register drive/reset expressions | Same formal evaluator and separate stable roots are used. |
| Missing/unsupported sink type | Run fails with a useful diagnostic, never invents UInt1. |
| Existing invalid-free examples | Legacy API and result definitions unchanged; formal runner agrees. |
| Formal assertion on an invalid bit | `output=0` does not admit a forall-choices proof; a true choice supplies a counterexample. |
| Assume on invalid bit | Legal trace restricts exactly selected choices, consistently on all prefixes, without fixing other sites. |
| Prefix and empty traces | Choice indices and reported observation phase match full execution. |
| Actual flattened NutShell | Counts/sites/types recorded; successful execution evidence must be independent of assertion implications. |

Tests must include generated end-to-end Coq (not only evaluator unit tests) to
catch a generator that accidentally emits the old deterministic theorem despite
a correct new evaluator. Print Assumptions and kernel-check the regression
endpoints. Keep explicit failure counterexamples as closed computations or
proofs; do not replace the regression with admitted expected outcomes.
