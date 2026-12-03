# Lost Chisel/FIRRTL wiring annotations in the initial export

## Evidence and cause

The first `EmitNutCoreCoq` implementation used two separate stages:
`ChiselStage.emitChirrtl`, followed by `FirrtlStage.execute --input-file`.
The second stage did not read the first stage's annotation file.

`verification/source/NutCore.anno.json` contains 280 annotations, including
`firrtl.passes.wiring.SourceAnnotation`, `SinkAnnotation`, and a
`RunFirrtlTransformAnnotation` requesting `WiringTransform`. In particular:

| Pin | Source | Sink |
| --- | --- | --- |
| ConnectCheckerResult_UniqueIdReg | NutCore.ISU.resultRegWire | NutCore.WBU.regVec |
| ConnectCheckerResult_UniqueIdCSR | NutCore.CSR.resultCSRWire | NutCore.WBU.csr |
| ConnectCheckerResult_UniqueIdEvent | NutCore.CSR.resultEventWire | NutCore.WBU.event |
| ConnectCheckerResult_UniqueIdITLB | NutCore.EmbeddedTLBExec.resultTLBWire | NutCore.WBU.itlbmem |
| ConnectCheckerResult_UniqueIdDTLB | NutCore.EmbeddedTLBExec_1.resultTLBWire | NutCore.WBU.dtlbmem |
| ConnectCheckerResult_UniqueIdMem | NutCore.NutCore.mem | NutCore.WBU.mem |

The initial flattened model contains all 32 `backend_wbu_regVec_i` as
`validif(UInt<1>(0), UInt<64>(0))`, rather than connecting them to the DUT's RF
source. For x0 specifically, the source `backend_isu_resultRegWire_0` is hard
zero at low-FIRRTL line 17811, but the checker sink `backend_wbu_regVec_0` is an
independent false-validif at line 57072. `backend_wbu_checker_io_result_reg_0`
connects to that sink at line 57190. Its generated x0 assertion is index 77
(`backend_wbu_checker_assert_20`, Checker.scala:205); its predicate is the
comparison node `backend_wbu_checker__T_83`.

With explicit formal invalid choices, a false-validif payload of zero does not
force its result to zero. Therefore a proof that the actual DUT x0 source is
zero cannot establish the checker x0 comparison on this disconnected model.
This is an export/integration bug, not one of the processor bugs reported in
the paper, and not a reason to fix invalid choices to zero.

## Repair and proof scope

The export must pass the emitted `NutCore.anno.json` into the FIRRTL stage and
run its requested wiring transforms before flattening. Restoring only x0 would
leave the other checker interfaces disconnected; all recorded source/sink pairs
must be retained.

The old assertion-99 proof remains a correct proof of its precise old generated
AST and theorem: the ALU instruction-format condition is a local tautology.
However, that proof does not validate the claim that the old AST faithfully
represents the synchronized Chisel DUT. Existing provenance hashes and original
artifact baselines must be preserved when regenerating the corrected model.
Generated files must be regenerated through the exporter/translator rather than
edited to patch missing connections by hand. The old model's proven local
arithmetic contracts likewise require ID/AST revalidation before use on a new
export.

The integration owner is exporting a separate corrected model under
`verification/reexport`; results of its wiring audit are appended below after
the export completes. No full-circuit counterexample or assertion-77 proof is
claimed by this source-level audit alone.

## Corrected candidate audit

The corrected export `verification/reexport/NutCore.lo.fir` has SHA256
`e66e46cb339a66abf2ba46b3e7da1aacf00da0c1ee2f7b3e86d5ed8aba2369a4`.
Running `python3 verification/scripts/audit-export-wiring.py` checks every
RF, CSR and Event checker port by following the actual low-FIRRTL node/connection
aliases back to its corresponding annotated DUT source. All **73/73** paths
pass: 32 RF elements, 36 CSR fields and five Event fields. Full line numbers,
expressions and intermediate aliases are recorded in
`verification/reports/reexport-wiring-audit.json`.

For x0, the restored path is:

```
checker_io_result_reg_0
  <- backend_wbu_regVec_0
  <- backend_wbu_ConnectCheckerResult_UniqueIdReg_0
  <- backend_resultRegWire_0
  <- backend_isu_resultRegWire_0_0
  <- backend_isu_resultRegWire_0 = UInt<64>(0)
```

(The first name has its common `backend_wbu_` prefix omitted.) The checker
comparison remains `backend_wbu_checker__T_83` at line 57231; its original
assertion label `backend_wbu_checker_assert_20` remains at line 57619.
The candidate identifier map gives DUT x0 source 46002, checker x0 port 8600,
comparison 8770, reference next-x0 9116, commit-valid 8603 and reset guard 8771.
These are candidate IDs, not replacements to be patched into the old model.

The restored CSR wiring does **not** make unassigned source fields deterministic:
`mstatush`, `cycle`, `MXLEN`, `IALIGN` and `ILEN` are still false-validif at their
original DUT source nodes. Their arbitrary-value interpretation must remain.
This is different from the repaired disconnected checker sink. Event fields
`valid`, `intrNO`, `cause`, `exceptionPC`, and `exceptionInst` all reach their
actual DUT source nodes. The audit checks connectivity to those source nodes;
it does not prove the source next-state logic or checker timing contract.

The candidate is suitable for migration **with respect to this RF/CSR/Event
wiring defect**, provided the old model and its certificates are archived and
all generated-AST-dependent proofs are regenerated/rechecked. This audit does
not establish all six annotation-pair semantics, full processor refinement,
assertion 77, or any new original endpoint theorem.

## Current main-model coverage

The audit now runs on `verification/NutCore.lo.fir` and also checks eight memory
fields and twelve fields for each of ITLB and DTLB. All 105 distinct checker
input paths reach their corresponding annotated source in the corrected main
model. `reports/current-wiring-audit.json` records the model hash and full paths.
The script rejects changes to this coverage count. This extends connectivity
coverage to all six interfaces; it does not prove bus protocols or field values.
