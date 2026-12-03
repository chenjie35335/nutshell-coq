# Proof status and extension order

## Export correction in progress

The corrected export has now replaced the main generated baseline. The previous
model, proof sources and reports are preserved in
`baseline/pre-wiring-fix.tar.gz`. The corrected-model assertion 99 now compiles
with no extra axioms, and its generated-file integration compilation passed.
Corrected-model assertion 98 also compiles with no extra axioms; its proof
invocation has now been inserted. Combined generated-file compilation passed;
both generated endpoints also report `Closed under the global context`.
Assertions 77, 98 and 99 have passed recursive kernel checking. The x0 endpoint
77 compiles with no extra axioms and has been
inserted; combined generated-file compilation for all three has passed, and
all three generated endpoints report `Closed under the global context`.
Hash-bound evidence is in `reports/corrected-endpoints-validation.json`.
The remaining 98 endpoints
are admitted. The old
assertion-99 recursive kernel check exited 0, but certifies only the archived
model. RF/CSR/Event wiring audit checked 73 restored paths successfully.

The exporter now passes the Chisel annotation file to the second FIRRTL stage.
The corrected generated definition prefix compiles. The regenerated
`NutCoreStatic` certificates and `ALUEncodingCone` compile with no extra axioms;
ALU canonical typing and the original endpoint also compile. LSU and x0
are also being connected to the actual corrected execution semantics.

The final target remains all 101 original assertions under the one original
instruction assumption. Local arithmetic facts, evaluator regressions and
archived-model proofs are not completed assertions of the corrected model.
`DUTAdd64Membership` and `DUTAdd64Evaluation` now compile without extra axioms:
successful actual module evaluation yields all eight original adder node
equations. Operand types/widths, function selection and architectural writeback
alignment remain to be connected to the arithmetic contract.
The optimized native evaluator returned `Some` for the corrected model's empty
input trace. Its equivalence to the original runner has passed kernel checking,
but the concrete CoqVM success certificate timed out after 1800 seconds. The
unfinished witness theorem was removed and the attempt retained for diagnosis;
full execution nonvacuity is not yet kernel-certified. Further progress requires
a more efficient checked certificate rather than rerunning the same computation.

## Instruction stages

1. I register/immediate arithmetic, bitwise operations, shifts and LUI/AUIPC:
   establish decoder and operand contracts, then the shared RF update relation.
2. I branch/jump control: extend the joint RF/PC invariant for link writes,
   redirection, flushing and instruction alignment.
3. I loads/stores and FENCE: requests, response queues, widths, data, masks,
   stalls, exceptions and the existing reference FENCE abstraction.
4. M: multiplication and division, including zero-divisor/overflow results and
   the multicycle handshake. Reuse the existing RF commit invariant.
5. C: compressed decoding, instruction assembly and PC+2; reuse the I-family
   operand/effect contracts where the two models actually implement the same
   semantics. Do not assume C address-alignment exceptions are modeled.
6. Existing Zicsr and MRET/SRET domain: CSR effects, permission failures,
   trap entry/return, cause/EPC/tval and interaction with memory translation.

Each stage is a proof decomposition. A theorem with a smaller instruction-domain
premise must ultimately be combined with the other cases to discharge the exact
generated endpoint. None may replace or weaken the final instruction assumption.
Known implementation errors remain separate counterexample obligations.

## Established artifacts

- Synchronized Chisel exports to a single flattened Low FIRRTL top with 101
  assertions and one assume. No dead-module duplicate assertions are included.
- The generated definition prefix compiles with Coq 8.20.1 after correcting the
  generator's very-large-list stack overflow. Generated-code edit checking is
  implemented; the corrected baseline currently has no proof replacements.
- `LoExpressionFacts.v`: 19 closed expression/checker/local-instance facts.
  These still require an execution-history-to-node-equation bridge for NutCore.
- Tool initialization and large-model regression proofs have been checked;
  source identities and commands are in the corresponding `tool-*.md` reports.

## Current execution work

Legacy LoCircuit rejects `Sinvalid` and treats false `validif` deterministically.
This is not a sound way to quantify arbitrary hardware invalid values. Separate
formal expression/execution/property APIs now preserve the legacy API and make
choices explicit. The generated formal endpoints quantify all choices and use
the same choices across trace prefixes. Small-circuit regressions and generic
lemmas are closed; this is not a proof of the large NutCore execution or ISA.

Execution must also admit the actual zero-latency queue memories and the
standard no-reset register encoding. Successful evaluation must be established
independently before using successful-run implications to claim safety. See
`EXECUTION-AUDIT.md` and `INVALID-SEMANTICS-PLAN.md`.

### ADD output mux bridge (2026-12-02)

`DUTAdd64Mux.add64_mux_false_64_65` now compiles with `Closed under the global context`: a formal node equation for an inactive mux branch, UInt64/UInt65 branch types, and a 65-bit selected value imply the selected value is preserved. The proof explicitly simplifies empty memory-reader lookup and zero extension before applying `dut_fit_at_width`. This is a conditional output-selection lemma, not an original assertion endpoint. Recursive kernel check of this module and `DUTAdd64RunContract` launched in session 98517; results pending. The generated-file audit still reports exactly three permitted proof replacements and 98 admissions.

`DUTAdd64MuxChain.v` now compiles both `add64_actual_mux_chain` and `add64_selected_actual_mux_chain`, both Closed under the global context. The second derives all ten inactive selectors from ADD function 64 and actual comparison/bit-extraction equations; then the actual final mux node 45568 equals adder node 45791. Node equations, frontier types and adder width remain explicit, so this is not yet a full evaluation or ISA endpoint. See reports/add-mux-chain-validation.json.

`DUTAdd64SelectionEvaluation.add64_selection_evaluation` compiled Closed: actual 21-node membership/bounds certificates plus successful full eval yield the selection equations on a common actual state/types witness. `DUTAdd64CombinedEvaluation` is compiling to combine that witness with the eight arithmetic nodes, runtime input types and input widths (session40578); do not yet treat the pending combined theorem as validated.

`DUTAdd64CombinedEvaluation.add64_evaluation_with_selection` now compiled (session40578 exit0), Closed under the global context. One actual settlement witness supplies both the 21 selection equations and eight arithmetic equations, the three input wire types and both operand widths. This supersedes the previous pending status.

`DUTAdd64Output.add64_output_low` compiled Closed (session75122 exit0). It proves the actual output connection shape yields low64 of final selection result, conditional on the actual connection equation and UInt64 destination type. Full output evaluation integration remains open.

Expanded SelectionEvaluation 62-node certificate now compiled Closed (76356 exit0). OutputTypes (19363 exit0) and OutputConnection (7035 exit0) compiled Closed, certifying UInt64 output declaration preservation and actual pending membership of statement17349. CombinedEvaluation updated to expose actual output connection and output type; recompilation pending.

CombinedEvaluation expanded theorem compiled Closed (74381 exit0): all 21 selection types and actual output connection/type now recovered from one actual successful evaluation. TypeSelectionBridge membership transport also compiled Closed (67429 exit0). DUTAdd64OutputContract is now composing these with arithmetic/selection/output lemmas; not yet validated.

`DUTAdd64OutputContract.add64_output_successful_evaluation` compiled Closed (25439 exit0). For any actual successful full eval, ADD function64 yields actual ALU output41695=(src1+src2) mod2^64. All node/type/width premises are derived from that evaluation. This is an actual ALU contract, not a retirement/reference assertion; decode, operand source and architectural writeback remain open. Generated-run wrapper is compiling.

`DUTAdd64OutputRun.add64_output_successful_run` compiled Closed (7100 exit0): successful generated_lo_run yields actual ALU output modular-add observation. Recursive kernel validation of the new aggregate remains pending. Source/AST writeback tracing recorded in reports/add-writeback-path.json: ALU41695 -> EXU8260 -> pipeline register7452 -> WBU7863 -> selection8610 -> WB8024/8025. Pipeline history and enable8256 are essential; current ALU output cannot be identified with current writeback without them.

`WBUALUSelection.wbu_alu_selected_lane` compiled Closed (48530 exit0), along with five local lemmas. Selector0 activates validif payload, four muxes preserve ALU lane0 up to fit64; intermediate node types derive from the actual node equations. Frontier types/node equations and actual wire/pipeline bridges remain open.

Recursive coqchk of DUTAdd64Mux and DUTAdd64RunContract completed successfully (98517 exit0). New recursive check launched for DUTAdd64OutputRun and WBUALUSelection; its result is pending.

WBUALUTypes/Nodes/Connections/Evaluation/WireFacts all compiled Closed. WBUALUEvaluation recovers all local selection premises and wiring from one actual successful complete evaluation. WBUALUContract is composing these to relate actual RF writeback data8025 to pipeline ALU lane register7452 when selector7879=0 (session73599 pending).

`WBUALUContract.wbu_alu_successful_evaluation` compiled Closed (73599 exit0). Actual successful full evaluation and selector0 suffice for WBdata8025=fit64(current7452); all local node, type and connection facts have been discharged. WBUALURFWrite and DUTAdd64OutputWidth are compiling for two-cycle composition.

WBUALURFWrite.wbu_alu_writes_rf1 compiled Closed (27025 exit0): actual full eval plus ALU selection/reset/write/dest1 controls gives physical next x1=fit64(pipeline lane7452). ADDTwoCycleWriteback source now composes this with first-cycle ADD and pipeline carry, but is not yet compiled; output-width and pipeline dependency compilation still pending.

DUTAdd64OutputWidth compiled Closed (38413 exit0), recovering actual ALU output width64 from successful full eval. PipelineContracts frozen and compiled Closed by tool_reuse; ADDTwoCycleWriteback aggregate compiling session60149. Reference ADD arithmetic trace located actual nodes33904/33903 (statements31250/31251), recorded in reports/reference-add-cone.json; reference operand/retirement correspondence remains unproved.

ADDTwoCycleWriteback.add_two_cycles_write_x1 compiled Closed (60149 exit0): full two-cycle DUT datapath arithmetic through real capture, current-value carry, WBU mux and physical x1 edge update, conditional on explicit actual control signals. ReferenceADDArithmetic.reference_add_arithmetic also compiled Closed (83632 exit0) for actual RV64 reference nodes31250/31251, reusing existing modular-add arithmetic. Reference operand history, instruction arbitration and checker timing are not yet connected; no original assertion admission changed.

ReferenceADDOperandTypes compiled Closed (20914 exit0): actual 98-node two-port RF-read type propagation from32 UInt64 input wires. ReferenceADDNodes original2-node snapshot compiled Closed (88562 exit0), then expanded to100 actual nodes and is recompiling73789; ReferenceADDFrontier32 declaration/frame certificates compiling62067. This is reference operand typing progress, not DUT/reference RF state correspondence.

ReferenceADDNodes100-node actual certificate compiled Closed (73789 exit0); ReferenceADDFrontier32 wire declarations/frame compiled Closed (62067 exit0); LoTypedNodeWidth compiled Closed (57033 exit0). ReferenceADDEvaluation same-snapshot and ReferenceADDTypeMembership transports compiling, with ReferenceADDContract source ready to remove all arithmetic local premises. No reference next-register/arbitration/checker endpoint claimed.

ReferenceADDContract.reference_add_successful_evaluation compiled Closed (15862 exit0) after fixing explicit statement instantiation of Forall_forall. Full actual eval alone implies reference internal ADD candidate33903=operands33906+33905 mod2^64, eliminating node/type/width assumptions. This is not yet selected architectural update. Original x1 endpoint identified as assertion76, predicate8768 (stmt55390) compares8598/9113; enable8603 comes from commit register8388 with actual driver55985. The WBU RegNext commit timing requires a following observation cycle after the proven physical x1 update.

Checker x1 observation path traced through actual16545/16638/56285/56631/55759/55879: physical45963→46001→8208→7843→7844→8597→assertion input8598. CheckerX1Types and CheckerX1Connections compiled (72359/70730 exit0); CheckerX1Nodes compiling85302. ADDThreeCycleObservation composes actual next-register→current carry to observe two-cycle ADD write on next evaluation (67699 pending).

ADDThreeCycleObservation compiled Closed (67699 exit0); CheckerX1Evaluation compiled Closed (79268 exit0); CheckerX1Contract compiled Closed (31626 exit0), connecting actual checker DUT input8598 to fit64(current physical x1). ADDCheckerObservation is compiling their composition; original assertion76 still needs reference selected next-register equality and full control/history invariants.

Recursive coqchk of DUTAdd64OutputRun and WBUALUSelection passed (61602 exit0). New aggregate recursive kernel check launched for ADDThreeCycleObservation, CheckerX1Contract and ReferenceADDContract; result pending.

Reference selected-x1 path recorded in reports/reference-add-x1-output-path.json:83 vertices,4 Eref edges and78 MUX data edges (3 true75 false). No path edge traverses a condition, but branch decisions remain unproved. LoUIntMuxNode.uint64_mux_node_value compiled Closed (81425 exit0), preserving the exact formal choice/site semantics and enabling later path transport. ADDCheckerObservation session78728 still compiling.

ADDCheckerObservation.add_three_cycles_checker_x1 compiled Closed (78728 exit0): actual DUT-side checker input8598 satisfies the ADD arithmetic relation under explicit3-cycle control conditions. Reference path guards are now traced through223 decode nodes with frontier9772(valid),14936(inst32),15936(rd). Concrete ADD x1,x2,x3 decoder example is compiling54842 before generalizing the path certificate; frontend scope unchanged.

ReferenceADDDecodeExample compiled Closed (54842 exit0) for actual ADD selector33834 on instruction0x003100b3. ReferenceInstructionType compiled Closed (14141 exit0), propagating input9773 UInt32 through actual instruction-selection nodes22947–22949. Generated ReferenceADDPathDecodes proof covers76 actual selector obligations through223 nodes and is compiling99014; ReferenceDecodeNodes226-node certificate compiling40360. This concrete-instruction subcase does not alter frontend scope or claim full ISA completion.

ReferenceDecodeNodes226 actual-node certificate compiled Closed (40360 exit0); ReferenceDecodeFrontier input9773 UInt32 and valid9772 UInt1 declaration/frame certificates compiled Closed (40983 exit0). ReferenceDecodeEvaluation same-snapshot source now compiling. Full76-selector concrete ADD proof session99014 remains live; no successful result inferred from elapsed time.

ReferenceDecodeEvaluation actual same-snapshot theorem compiled Closed (80188 exit0). ReferenceDecodeTypedEvaluation is compiling82381 to derive actual internal instruction UInt32 and valid UInt1 from that snapshot. Original223-arrow decoder theorem99014 still live; a separate compact Forall-list representation of the same223 actual equations and76 conclusions is compiling67459, avoiding repeated elaboration of each actual statement as a theorem argument. Neither decoder aggregate claimed complete.

Reference final-x1 path type dependencies extracted:160 target identifiers,1673 Snode type dependencies,35 typed Swire/Sreg frontier fields, no unresolved frontier. See reference-add-path-type-dependencies.json; extraction itself is not a proof. scope_audit assigned independent chunked/topological Coq type propagation and actual-settle frontier bridge. This addresses the remaining output-path typing obligations without retaining160 permanent hypotheses.

LoSelectedPath generic UInt64 selected-edge/path composition and ReferenceADDOutputPath exact82-edge instantiation written. The latter includes actual AST equality and connectivity certificates, intended conclusion output9113=fit64(ADD candidate33903) under explicit edge_ready conditions. Generic proof is compiling68012 after correcting binder names and dependent bool destruction; neither new module counted validated yet. Type/control obligations remain explicit pending independent certificates.

LoSelectedPath compiled Closed (68012 exit0); ReferenceADDOutputPath compiled Closed (71213 exit0), including exact actual AST map and82-edge connectivity certificates; LoSelectedPathFacts compiled Closed (82452 exit0), separating equation/type/control premises. ReferenceOutputPathMembership compiling15434 to obtain all path equations from actual successful evaluation. Conditional path theorem is not architectural update or original assertion completion.

ReferenceOutputPathMembership compiled Closed (15434 exit0); ReferenceOutputPathEvaluation compiled Closed (18941 exit0), deriving all82 actual edge equations from one successful full evaluation via ActualFlatEdgeView. Type/control conditions remain. ADDControlledWriteback now compiling49681, replacing later WBU selector/destination/write-enable assumptions with proven earlier capture/reset/flush/EXU control conditions from frozen WBUControlContract.

Recursive coqchk ADDThreeCycleObservation/CheckerX1Contract/ReferenceADDContract completed exit0 (46249). Reference rd15936 dependency traced through903 Snode with only valid9772/inst14936 frontier, no validif; tool_reuse assigned this separate value-flow obligation. The223-node decoder proof variants both remain live and their glob locations have advanced into proof bodies. A view-parametric output-path equation lemma is compiling to align upcoming type/control proofs on exactly the same witness.

ADDControlledWriteback.add_two_cycles_with_captured_controls compiled Closed (49681 exit0). Later WBU selector/destination/write-enable assumptions have been replaced by actual earlier EXU capture/reset/no-flush/fuType/destination/masked-wen conditions and proven control-field/valid carry. Raw decode to EXU control/mask remains open.

ReferenceOutputConditions compiled Closed:77 guard values (76 decode signals plus valid) and actual rd UInt5/value1 imply every condition on the82-edge output path. ReferenceOutputPathView.vo is present; its same-edge-view equations are imported by ReferenceOutputViewContract, now compiling (66481), which composes equations/conditions/path transport with explicit type and guard premises. No additional original assertion is discharged. Decoder sessions99014/67459 were polled and remain live.

ReferenceOutputViewContract.reference_output_view_selected compiled Closed (54080 exit0), composing all82 actual equations and branch conditions on one explicit edge_view. Types,77 guard values and rd type/value remain explicit obligations. This supersedes66481 failure (missing explicit te parameter, corrected). No original assertion admission changed.

ReferenceDecodeView.reference_decode_view_equations compiled Closed (59367 exit0), exposing226 actual decode equations on the same explicit edge_view as the output contract. Earlier75395 missing-type placeholder fixed with explicit projections. Decoder aggregate sessions99014/67459 still live at polling. Type-flow checker diagnosis: extra target33904 is correctly UInt65 (ADD carry), whereas final33903 and159 other targets are UInt64; scope_audit is constructing accurate mixed certificate, not altering circuit semantics.

ReferenceDecodeViewTypes compiled Closed (98177 exit0): actual settle frame preserves input9773 UInt32 andvalid9772 UInt1, then actual three-node instruction selection entails internal14936 UInt32, all on explicit shared edge_view. Previous37748 placeholder-store inference failure fixed with explicit store projection. Original audit still3 replacements/98 admissions.

ReferenceADDInstructionSelection.reference_add_instruction_selection compiled Closed (7242 exit0). Actual22947–22949 mux/ref equations propagate input0x003100b3 to internal14936 under valid9772=true and accept41233=true; acceptance is not assumed unconditional. Extracted accept cone156nodes/frontier9626,9650,9688,9765,9766,9767, recorded reference-instruction-accept-dependencies.json. Full instruction input bridge and state acceptance remain open.

ReferenceOutputTypedContract.reference_output_view_selected_typed compiled Closed (51259 exit0): all82 path type premises eliminated using frozen ReferenceAddPathEdgeTypes same-view theorem. Only77 guard values and rd type/value remain for selected output9113=fit64(candidate33903); original assertion still open. ReferenceDecodeValueFlow now compiling42139, reusing proven generic ValueFlowCertificates for223nodes/76decode outputs.

ReferenceDecodeValueFlow.reference_decode_flow_values compiled Closed (42139 exit0): all76 actual selector values derived via223-node value-flow certificate. CertificateVM1.667s/Qed1.152s. This replaces two slow direct-rewrite variants; sent cancellation to99014/67459 after successful equivalent result, not due observation timeout. Same-view membership/guard composition remains next.

ReferenceDecodeFlowView compiled Closed (84112 exit0): relative223-of226 membership certificate plus same-view equations/type entails all76 decode values; adding actual valid=true entails all77output guards. No type/node-equation premises remain. ReferenceADDInstructionView compiles87468 to tie internal instruction to input9773 plus actual valid/accept.

ReferenceADDInstructionView.reference_add_instruction_in_view compiled Closed (87468 exit0), removing local input type and three-node equation premises on explicit edge_view. scope_audit identified41233 as ifetch translation resultStatus (not opcode validity), with M-mode/VM-disabled bypass case being proved separately; Sv39 CSR/PTW consistency remains open.

ReferenceADDSelectedOutput.reference_add_input_selected_output compiled Closed (98198 exit0): input ADD+valid+ifetch success+rdtype/value suffice for actual final reference output=fit64(internal candidate), no local equation/type/decodeguard premises. ReferenceADDSelectedArithmetic compiles98174 to combine existing arithmetic using actual root uniqueness.

ReferenceADDSelectedArithmetic first98174 failed only at missing Some_inj import; added ssrfun and compiling54312. Reference operand selection traced exactly:33906→9760(x2)32edges,33905→9758(x3)31edges for rs1 index21679=2 and rs2 index36247=3. ReferenceADDOperandPaths actual AST/connectivity/conditional value proofs compiling93214; node/type/condition discharge remains. tool_reuse rd903 certificate is Closed and same-view bridge underway, then requested rs1/rs2 index value proofs. No original assertion replaced.

ReferenceADDOperandPaths compiled Closed (93214 exit0): both actual AST/connectivity certificates and63-edge conditional operand-path value proofs passed. These still require edge-ready facts; no architectural operand correspondence is claimed yet.

ReferenceADDSelectedArithmetic compiled Closed (54312 exit0): actual final reference9113 numeric equals internal operands sum mod2^64 under explicit input/valid/ifetch/rd conditions. ReferenceADDOperandConditions compiled Closed46401: index21679=2/36247=3 withUInt5 yield all path branch conditions. ReferenceADDOperandView compiled Closed64088: all63actual edge equations recovered from one actual view. OperandTypesView compiling19250, reusing existing1673-node typeflow with extended operand target set.

ReferenceADDOperandTypesView compiled Closed (19250 exit0): all operand-path branch types now derive from same actual view via extended target certificate over existing1673-node propagation. ReferenceADDOperandContract compiling9274 to combine both paths; only read-index UInt5/value2,value3 remain explicit.

ReferenceADDInputArithmetic compiling62069, using new ReferenceAddRDView.vo to remove rdtype/value from final arithmetic statement; required input ADD/valid/ifetch-success remain. OperandContract9274 failed only at implicit List.Forall_app list inference; explicit two edge lists supplied, recompiling86679. Do not count either aggregate as passed yet.

ReferenceADDOperandContract compiled Closed (86679 exit0): same actual view and rs1/rs2 UInt5/index2,index3 imply both operand values=fit64(reference RF inputs9760/9758); no path conditions/types/equations left. ReferenceADDInputArithmetic compiled Closed (62069 exit0), removing rd assumptions entirely through actual903-node same-view proof. ReferenceADDRFArithmetic compiles86777 to replace internal operands with actual RF input values. Independent recursive coqchk for the two completed aggregates started with bytecode compiler enabled.

ReferenceADDRFArithmetic compiled Closed (86777 exit0): final reference x1 output equals (RF input9760+RF input9758)mod2^64, eliminating internal arithmetic operands. Read-index values/types remain, with tool_reuse proving their704-node decode; ifetch-success conditional remains. ReferenceADDMMODEArithmetic compiling66024 to eliminate ifetch-success in reference privilege3 case. Recursive coqchk64312 still live at last polling.

ReferenceADDMMODEArithmetic compiled Closed (66024 exit0), replacing ifetch-success with reference privilege3; uses actualMmode bypass and903-node rd proof. ADDControlledChecker compiles80710, propagating proven previous EXU control capture into third-cycle checker observation. Original3/101 unchanged. Recursive coqchk64312 remains live.

Reference RF state boundary traced: inputs9760/9758 read current Sreg9759/9757 via54612/54613. Declarations54146/54147 and next drivers54531/54532 distinguish reference state feedback from combinational path; drivers must not be used as pending combinational equations. Recorded reference-add-rf-state-boundary.json. Remaining DUT/reference operand relation needs actual history invariant.

ADDControlledChecker.add_three_cycles_checker_captured_controls compiled Closed (80710 exit0), deriving laterWBU selector/dest/wen for actual third-cycle checker arithmetic from earlier EXU capture controls. Later control assumptions removed; early issue/decode/history remain.

ReferenceRFInputRegisters compiled Closed (86765 exit0): both reference x2/x3 input wires provably read fit64 of actual current reference registers9759/9757 on same view. Connection AST membership, pendingness and destinationtypes all discharged; next-state register drivers are not mistaken for combinational equations.

Independent recursive coqchk ReferenceADDInputArithmetic+ReferenceADDOperandContract completed64312 exit0 with bytecode compiler enabled; report reference-add-input-operand-kernel-validation.json. ReferenceADDCurrentRFArithmetic compiling76093, using proved input→current reference registers; read-index premises still explicit pending RSView. Generated audit unchanged3/98.

ReferenceAddRSView now frozen/coqc41202 exit0 Closed per tool_reuse, eliminating both rs index/type premises from actual internal ADD+valid. Prepared ReferenceADDArchitecturalContract.v combining same-view M-mode fetch success, instruction transport,704-node rs decode and current reference RF arithmetic; not compiled yet, awaiting still-live76093 prerequisite. Reference RF carry/reset assigned tool_reuse; issue→EXU control capture progressed independently by scope_audit.

ReferenceADDCurrentRFArithmetic compiled Closed (76093 exit0): final reference9113 equals current referenceRF9759+9757 mod2^64 under explicit read-index/input/valid/ifetch premises. ReferenceADDArchitecturalContract now compiling to remove index/type/ifetch premises through actual same-view RSView and M-mode fetch proof.

ReferenceADDArchitecturalContract compiling37806 to give finalreference x1=currentreferencex2+x3 mod2^64 from only actual eval/view,inputADD,valid,privilege3. CheckerX1Equality local actual comparator lemma written to turn equal64-bit numerical observations into originalpredicate8768=true; first61476 rewrite normalization failure corrected, compiling36938. No assertion admission changed.

CheckerX1Equality.checker_x1_numeric_equality compiled Closed (11684 exit0), deriving actualpredicate8768=true from its actual node equation, twoUInt64 types/64bit widths and numerical equality. eqseqE rewrite fixes previous normalization issue; all premises explicit. This is local comparator soundness, not originalassert76 completion. ArchitecturalContract37806 still live.

ReferenceADDArchitecturalContract.reference_add_mmode_current_rf compiled Closed (37806 exit0), leaving only actual eval/view,inputADD,valid,M-mode as premises for final referencex1=currentreferencex2+x3 mod2^64. No internal decode/index/type/width/ifetch premise remains. CheckerX1EqualityView compiling44269 to derive original predicate truth from actual-view numerical equality alone.

CheckerX1EqualityView.checker_x1_equal_in_view compiled Closed (44269 exit0): actual same-view numerical equality alone implies originalpredicate8768=true. BothUInt64 types/64bit widths andactual comparator node55390 pluswireconnections55879/54455 derived from view. Original assertion76 still not discharged: cross-processor equality/history/run coverage remains.

ADDAlignedChecker.add_aligned_three_cycles_predicate written/compiling49741: actual three DUT evals plus final same-view reference Mmode ADD result imply originalpredicate8768=true under explicit early DUT controls and two cross-cycle operand equalities. These history equalities remain premises, so not originalassert76 proof. Traced ref observation inputs:9773←8901←8602=bits31:0(current Sreg8387),8387.next←7920;9772←8900←8603←current Sreg8388,8388.next=mux(reset7922,false,valid7921);referencepriv9626←current Sreg9625. See reference-add-observation-input-paths.json.

ReferenceValidTypes compiled50108 exit0: static UInt1 type/frame certificates for9772/8900/8603. ReferenceValidCommit written to derive referencevalid9772=true from actual current commitreg8388=true via threeactual connections; compiling afterTypes. This does not yet establish commit register value from previous WBUvalid/reset. ADDAlignedChecker49741 remains live, not counted complete.

ReferenceValidCommit.reference_valid_from_commit_register compiled Closed (96287 exit0): actual current commitreg8388=true entails referencevalid9772=true through3actual connections andderivedUInt1 types. CommitRegisterBindings script/source generated for actualreg8388 decl55749/driver55985(clock7923), compiling5283; next control/carry proof remains. ADDAlignedChecker49741 still live.

CommitRegisterBindings compiled89145 exit0 after adding explicit seq nat for empty positions; CommitRegisterContract compiling47580 to derive nextcommit and following referencevalid from actual previousWBUvalid/noreset. ADDAlignedChecker49741 terminated on malformed conjunction (Python multiline escape removed backslash before let); corrected actual source, recompiling28035. No proof result claimed for failed aggregate.

CommitRegisterContract compiled Closed (64294 exit0): actual priorWBUvalid/noreset yields nextcommit8388=true and following referencevalid9772=true. Missing sourceUInt1 type in first47580 attempt fixed by existing WBUControlFields.control_type. CommitInstructionBindings17236 andReferenceInstructionInputTypes50304 compiled exit0; actualinstruction Sreg8387 declaration/driver and3destinationUInt32 types ready for carry/connection proof.

ReferenceInstructionCommit compiled Closed (74242 exit0): actual current commitreg8387=from_nat64 ADD entails actual refinput9773=from_nat32 ADD, no node/type premises. CommitInstructionContract first81307 failed on redundant fit-idempotence rewrite; made rewrite optional, recompiling87093. ADDAlignedChecker28035 remains live at polling.

CommitInstructionContract compiled Closed (87093 exit0): actual instruction register driver/carry gives after8387=fit64(before7920). CommitObservation now compiles to combine previousWBU inputADD/valid/noreset into next referenceinputADD/valid; no reference-input assumptions added. ADDAlignedChecker28035 remains live.

ADDAlignedChecker.add_aligned_three_cycles_predicate compiled Closed (28035 exit0): actualDUT3cycle arithmetic, actualreference Mmode ADD and actualcomparison combined to predicate8768=true. Explicit earlycontrol and two operandhistory equalities remain, so not originalassert76 completion. CommitInstructionContract87093 alsoClosed; CommitObservation95171 stilllive.

CommitObservation.add_commit_observation compiled Closed (95171 exit0): earlier actualWBU instructionADD/valid/noreset yield following actual referenceinstructionADD/valid. Next WBUInstructionBindings32896 andWBUInstructionTypes16008 compiling for EXU7678→8008→8317→captured7566→7920 real history, avoiding direct priorWBUinstruction assumption.

WBUInstructionBindings32896 andWBUInstructionTypes16008 completed exit0: actualEXU→WBU instruction mux/wires and all5UInt64 frontier facts certified. WBUInstructionContract compiling24345: two linkedactual views with capture8256 nonzero should entail afterWBU7920=fit64(beforeEXUinstruction7678), deriving bothsource wires, actual register capture/carry andoutputwire. ADDAlignedChecker recursivecoqchk23022 remains live.

WBUInstructionContract24345 failed because generator slice used capture_fu prefix matching capture_func and omitted capture lemma. Inserted actual capture_instruction proof with exact source boundaries; recompiling37191. ADDCommitObservation.v prepared (not compiled yet) to combine actual EXUinstruction/capture/noreset/noflush→WBU instruction+valid→following referenceinstructionADD+valid across3linkedviews. No new original assertion claim.

WBUInstructionContract.wbu_instruction_two_views compiled Closed (37191 exit0), removing source/output wiring/type/driver/carry premises for actualEXU→WBU instruction capture. ADDCommitObservation now compiling to reach referenceinput across3views. ADDObservedChecker source prepared to eliminate finalreference input/valid assumptions in alignedchecker, not yet compiled.

ADDCommitObservation.add_three_views_reference_observation compiled Closed (85765 exit0): actual EXU instruction/capture/noreset/noflush and middle commit reset zero derive final reference ADD instruction and valid. DUTAddMaskedWriteEnable.dut_add_masked_wen_from_control log reaches Qed and Closed: actual raw EXU wen=true and fu=0 imply masked wen=true, deriving all six Boolean field shapes from real UInt1 connections. ADDRawControlChecker now prepared to remove masked-wen premise from the observed checker. Original admissions remain98.

DUTOperandInputTypes compiled82534 exit0 Closed: actual runtime UInt64 types for both ALU operand inputs, EXU source wires, and current pipeline registers. DUTOperandRegisterView generated from actual six statements, compiling73371: both operand inputs traced through fit/extract to current EXU registers7574/7572 without external local equation assumptions. Their actual update drivers are56776/56777, mux nodes56103/56104 select ISU8326/8325 on capture8324. ADDRawControlChecker original71211 handle missing with no completed artifact; retry93254 confirmed live. ADDObservedChecker14082 handle missing and no .vo, not counted completed. Generated-line audit still3 replacements/98 admissions.

DUTOperandRegisterView compiled44265 exit0 Closed for both actual ALU input paths:41619 via41415/7956 reads current7574,41618 via41413/7955 reads current7572, preserving exact fit/extract semantics. First attempt73371 failed on omitted local helper arguments; corrected generator and regenerated. DUTIssueOperandBindings92921 and DUTIssueOperandTypes13477 compiling; prepared DUTIssueOperandContract with actual capture8324 from ISU8326/8325 into7574/7572 and next-view carry. These are building blocks, not an operand-history invariant or original assertion completion.

DUTIssueOperandBindings92921 and DUTIssueOperandTypes13477 finished exit0; actual two register declarations/drivers, capture mux membership, pending-frame and same-view types established. DUTIssueOperandContract compiling95769 for two-view ISU8326/8325→EXU7574/7572 captures. DUTOperandRegisterContract compiling36153 to normalize actual extract/fit chain into a single fit64 of current EXU registers. ADDRawControlChecker93254 confirmed live, still loading large dependency set; not counted complete.

DUTIssueOperandContract compiled95769 exit0 Closed: capture8324 entails next-view current7574=fit64(previousISU8326),7572=fit64(previousISU8325). Prepared DUTIssueALUOperands to compose with actual ALU input connections. Operand normalization36153 failed only on implicit n argument to low_as_extract; corrected to explicit @ application and recompiled. No generated code changes or new assertion completion.

DUTOperandRegisterContract compiled39889 exit0 Closed: both ALU operands equal fit64 of actual current EXU source registers; extract/fit normalization proved. DUTIssueALUOperands now compiling to compose the proven ISU capture with these two actual connections. ADDRawControlChecker93254 failed with stack overflow during dependency import (311s), before theorem checking; rerun55963 uses OCAMLRUNPARAM=l=64M, no semantic/proof changes. ISU OR-of-masked-branches frontier recorded in dut-isu-operand-frontier.json; RF read cannot be treated as unconditional because forwarding/source-kind selection remains to prove.

Extracted full actual Snode cones of ISU operand outputs46005/46004:136 nodes,45 frontier signals. DUTISUOperandNodes compiling13284; actual-view equation bridge prepared. Two Evalidif nodes16311/16361 occur at the zero-index bases of RF mux chains; invalid choices must remain arbitrary, and ADD rs1=2/rs2=3 must select paths that exclude these bases. Do not feed the entire cone unchanged to invalid-free value-flow certificates. DUTIssueALUOperands97817 remains live after dependency import.

DUTIssueALUOperands97817 compiled exit0 Closed: actual capture8324 implies next ALU41619=fit64(previousISU8326),41618=fit64(previousISU8325). DUTISUOperandNodes13284 also compiled exit0 Closed for136 actual node equations; same-view bridge84532 compiling. Extracted ADD RF paths: rs1index8099=2 selects46145→45960 through31 edges; rs2index8098=3 selects46094→45957 through30 edges. These selected paths exclude both Evalidif bases without constraining invalid choices. DUTAddRFPaths98004 compiling; index-condition proof source prepared, actual-view types/equations and forwarding integration remain.

DUTAddRFPaths98004 and DUTISUOperandView84532 compiled exit0 Closed: actual ADD read paths and same-view136-node equations available. DUTAddRFConditions42161 compiling index→branch predicates; DUTAddRFView46382 compiling selected61-edge actual equations; DUTISUOperandTypes53803 compiling type-flow certificate for93 path variables using46 actual frontier fields (corrects earlier prose count45). Frontier type extraction uses actual Swire/mk_freg declarations; arbitrary invalid choices preserved.

DUTISUOperandTypes53803 compiled exit0 Closed:136-node type propagation proves all93 selected-path variables UInt64 from46 frontier types. DUTISUOperandFrontier43049 now checks those46 types from actual declarations and pending preservation. Prepared DUTAddRFTypesView to remove path-type premises by combining the frontier proof and actual-view136-node equations. DUTAddRFConditions42161 log reached Closed for both read indices. ADDRawControlChecker55963 confirmed live under enlarged OCaml stack.
DUTAddRFView46382 and DUTISUOperandFrontier43049 completed exit0 Closed: selected RF edges have actual same-view equations; all46 frontier types derived without external type assumptions. DUTAddRFTypesView compilation launched after both prerequisites passed.

Prepared DUTAddRFContract to derive read results46145=fit64(x2reg45960),46094=fit64(x3reg45957) solely from actualview and read-index values8099=2/8098=3; type assumptions discharged via frontier facts. It awaits DUTAddRFTypesView41444, confirmed live. Recorded source/vo hashes for14 completed operand-chain modules in dut-operand-chain-validation.json; report explicitly excludes full refinement and recursive coqchk completion.

Prepared DUTOperandSelectors and compiling48753:18 actual selector nodes, eight target guard equations, all16 combinations of EX/WB forwarding flags. Source kinds remain register and indices2/3 for current ADD subcase; forwarding itself is not forced off. Next needs actual-view frontier/equation bridge and arbitrary64-bit masked-OR payload selection. DUTAddRFContract80338 and ADDRawControlChecker55963 were confirmed live at start of turn.

DUTAddRFContract80338 completed exit0 Closed: same actual view plus8099=2/8098=3 suffices for46145=fit64(current45960) and46094=fit64(current45957), no type/equation premises. DUTOperandSelectors48753 completed exit0 Closed for all16 EX/WB Boolean combinations and8 guard outputs. OperandForwardMux86503 completed exit0 Closed: arbitrary payload masked-OR equals priority selection EX→WB→RF for all four controls, not only forwarding-disabled case. DUTOperandSelectorView31213 compiling actual-view selector equations and four flag types; payload-to-actual-node connection still outstanding.

DUTOperandSelectorView31213 completed exit0 Closed: all18 selector equations and four forwarding-flag UInt1 types derived in actual view. DUTOperandSelectorContract56914 compiling eight actual guard results with only frontier value callbacks; no type/node-equation callbacks. ADDRawControlChecker55963 failed again with stack overflow during import after604s despite OCaml stack setting; retry61451 now additionally raises native stack from8192KiB to65536KiB. This is not a completed checker theorem and does not change original assertion counts.

Prepared OperandMaskedNode generic actual mux-node semantic bridge: sourceUInt64 plus Boolean guard implies masked64 payload. First compile80812 rejected reserved binder Type; renamed NodeType and retry launched. DUTOperandSelectorContract56914 failed at tactic selecting frontier type fact; added explicit identifier/type adapter for Forall and restarted83309. Neither failed aggregate counted complete. Native-stack checker61451 confirmed live this turn.

OperandMaskedNode proof exposed a reduction issue: cbn did not unfold DAC.value through its evaluator alias. Replaced with explicit unfold DAC.value and DAC.L evaluator reduction, preserving actual zero extension semantics. DUTOperandPayloadTypes60309 compiling actual UInt64 types for19 masked/OR payload nodes. SelectorContract83309 and native-stack checker61451 confirmed live; no new original assertion claimed.

DUTOperandPayloadTypes60309 completed exit0 Closed for19 actual payload nodes. SelectorContract83309 failed due shadowed local binder identifier; renamed helper binders, retry93191. Masked-node bridge needs explicit zero-extension normalization (zext0 is propositional, not definitional); updated proof and retry. Added OperandOrNode generic actual Bor-node bridge, compiling20967. These generic data lemmas are prerequisites for applying proven selector priorities to actual payloads.

DUTOperandSelectorContract93191 compiled exit0 Closed for eight same-view selector outputs, with only actual frontier values. OperandOrNode85435 and OperandMaskedNode2869 compiled exit0 Closed; latter needed Local Opaque DAC.fit to retain fit normalization interface while reducing actual evaluator. Generated eight actual masked payload view lemmas in DUTOperandMaskedView, compiling1194, connecting each actual Snode and derived sourceUInt64 type to generic mask semantics. Native-stack checker61451 status remains pending, not claimed complete.

Generated six actual OR payload view lemmas, DUTOperandOrView compiling99271. MaskedView1194 failed on an unconstrained proof placeholder; generator now builds explicit node equation and source type before invoking the generic theorem, retry17661. Added OperandFittedForwardMux to match the actual nested fit64/OR chain rather than silently dropping intermediate fits; compiling. Original3/98 unchanged.

DUTOperandOrView99271, DUTOperandMaskedView17661, and OperandFittedForwardMux38596 completed exit0 Closed: six real OR nodes, eight real mask nodes, and nested fit64/OR priority identity established. Prepared and launched DUTOperandForwardView to combine actual selector values and data nodes for both operands under all forwarding combinations. RF fallback still names zero-index-gated read46140/46090; index2/3 gate elimination and output wires remain before architectural operand contract.

OperandZeroGateNode83639 compiled exit0 Closed: actual mux with true→zero/false→payload equals mask64 of negated guard, preserving evaluator semantics. DUTOperandZeroGateView prepared/launched to use actual ADD index guards46146/46095=false and actual read-node types to derive46140=low64(46145),46090=low64(46094). DUTOperandForwardView62080 and native-stack checker61451 confirmed live; no claim of final retirement proof.

DUTOperandForwardView62080 completed exit0 Closed: both actual OR/mask output nodes equal priority-selected EX/WB/RF-gated data for arbitrary payloads and all forwarding flag combinations, under actual ADD source-kind/index/frontier values. DUTISUOperandOutput5500 compiling actual ref-node+Sfcnct paths46011→46005→8326 and46010→46004→8325, deriving types and retaining fit64. DUTOperandZeroGateView71271 still pending at initial poll.

DUTOperandZeroGateView71271 completed exit0 Closed: actual ADD indices discharge both zero-register gates without constraining invalid choices. Prepared DUTISUADDOperands, composing actual forwarding, gates, RF reads and output wires to state ISU8326/8325 as low64(EXdata if EX-forward, WBdata if WB-forward, otherwise physicalx2/x3). Awaiting output-wire module5500 before compilation; source-kind/index/forward values remain explicit and architectural history is not yet proved.
DUTISUOperandOutput5500 completed exit0; both actual output paths proved. DUTISUADDOperands compilation launched after prerequisite completion.

Prepared DUTADDOperandHistory to compose actual ISU ADD forwarding/RF selection with next-cycle ALU operand capture; awaits DUTISUADDOperands30685 prerequisite. Resumed independent reference x2/x3 ADD-hold work via authorized reference_hold_resume agent: existing ReferenceRFHoldTypesView.vo present, ReferenceRFHoldPathView.vo absent, requiring state audit and completion rather than assuming old pending work finished. No commits or original assertion replacement changes.

Started DUTAddOperandDecodeFlow24412:684 actual decoder nodes certify ADD operand source kinds both register and read indices2/3 (targets49911/49910/49907/49906), retaining original normal decoder frontier values. This addresses the remaining explicit source-kind/index premises rather than assuming them from opcode text; queue propagation still needed. DUTISUADDOperands30685 and native-stack checker61451 confirmed live this turn.

DUTAddOperandDecodeFlow24412 completed exit0 Closed:684 actual nodes derive ADD register source kinds and rs1=2/rs2=3 from normal decoder frontier. DUTAddOperandDecodeView now compiling chunk-based actual AST membership, same-view equations and derived frontier types, preserving the four original value conditions. DUTADDOperandHistory90654 confirmed live; reference-hold agent7584 also actively compiling prerequisite PathView.

Prepared DUTAddOperandDecodeOutputs for actual decoder wires48465/48464 source kinds and48461/48460 rs indices; destination type module DUTOperandDecodeOutputTypes now compiling. Outputs source uses new684-node decoded facts and four actual Sfcnct statements11754/11755/11758/11759. Queue transport of these four additional fields is still open. DecoderView1174 and OperandHistory90654 confirmed live.

DUTAddOperandDecodeView1174 completed exit0 Closed: actual same-view684-node decoder result now derives source kinds/register indices under four normal frontier values. Traced four additional queue fields in queue-slot0-operand-fields.json: slot0 registers857/854/845/842 through actual tail-selected mux/Evalidif paths to ISU8103/8102/8099/8098; declaration/driver and exact AST positions recorded for capture/carry proof. These are not yet established queue invariants.

Generated DUTQueueOperandSlot0Flow and launched compilation: four ADD source-kind/index fields through actual tail0 pop mux cone; unselected slots arbitrary. Stops at true-Evalidif frontier2173/2176/2185/2188, whose value justification will use existing QueueSlot0ValidIf rather than replacing invalid semantics. This does not establish queue pointer history or push/carry yet.

DUTQueueOperandSlot0Flow70740 compiled exit0 Closed:16 pop nodes with12 arbitrary other-slot words. DUTADDOperandHistory90654 compiled exit0 Closed: next-cycle actual ALU operands equal prior ISU priority-selected EX/WB/physicalRF data under actual capture and selector frontier values; reference alignment invariant still open. DUTQueueOperandSlot0Types76864 compiling17 actual frontier types; DUTQueueOperandNodes compiling20 real nodes including four Evalidif bases, same-view bridge prepared. Agent reports ReferenceRFHoldPathView44779 exit0 Closed; Cycles retry25073 now handles explicit actualview arguments.

DUTOperandDecodeOutputTypes52011, DUTAddOperandDecodeOutputs49347 and DUTQueueOperandSlot0Types76864 completed exit0 Closed: four actual decoder output values and17 queue frontier types now established. Prepared DUTQueueOperandValidIf four actual base-node lemmas using tail312=0 and original true-validif semantics; each conclusion is actual type plus fit of slot0 register, with no restrictions on invalid choices. Waiting actual node/view dependencies before compilation.

ADDRawControlChecker61451 finally passed dependency loading with increased native stack, then failed at final application because RawWen was passed instead of already-derived Wen; corrected and retry43024 launched with same stack settings. No semantic change or assertion completion claimed. Prepared DUTQueueOperandPopEquations to connect16 certified pop nodes to actual20-node view; awaiting QueueOperandView44894.

Prepared DUTQueueOperandPop: combines four original true-validif values,17 actual frontier types and16 pop equations. Interface only actualview,tail0 and four slot0 field values; other12 slot words read directly from actual store and remain unrestricted. Awaiting ValidIf71885/PopEquations82486 prerequisites. Agent reports ReferenceRFHoldCycles36952 exit0 Closed, including exact x2/x3 preservation across three actualviews with middle internalADD/valid/reset0; architectural-input wrapper4668 compiling.

QueueOperandPop41050 failed only at unfold syntax (missing comma); fixed generator and retry72556. Prepared DUTQueueOperandIssueWire for8 actual Sfcnct edges from four pop outputs to ISU8103/8102/8099/8098; actual destination type module compiling. Agent completed ReferenceRFHoldArchitectural4668 exit0 Closed: three linked views plus middle reference inputADD/valid/Mmode/reset0 imply exact next x2/x3 preservation, no internal instruction/width/ifetch premises; see reference-rf-hold-validation.json. Original count unchanged.

Prepared DUTQueueOperandSelector: actual tail0 + four slot0 fields and four actual forwarding flags derive all8 ISU selector frontier values using pop facts and real wires. This will remove direct source-kind/index wire assumptions from operand history once pending pop72556 and wire-type47223 finish. Both handles and checker43024 confirmed live, not restarted.
DUTQueueOperandIssueTypes47223 completed exit0; real8-edge wire module now compiling. Started independent recursive coqchk23132 for DUTADDOperandHistory and ReferenceRFHoldArchitectural with bytecode compiler/native-stack settings; validation pending, not counted passed.

Verified QueueOperandPop and QueueOperandIssueWire logs reach Qed/Closed: tail0 plus four actual slot fields now derive pop outputs and actual ISU source/index wires. DUTQueueOperandSelector compilation launched19449; still live during poll. Prepared DUTQueueADDOperandHistory to replace selector callbacks in two-cycle ALU operand history with actual queue slot fields and forwarding flags; not compiled yet, awaits selector. ADDRawControlChecker43024 and recursive coqchk23132 both confirmed live by handle polling; no completion claimed. Original assertions remain3/101.

Extracted actual four operand-field slot0 push cone (52 nodes,8 arbitrary frontier words); generated DUTQueueOperandPushFlow and reproducible dut-queue-operand-push-flow.py, compilation1762 pending. Fixed frontier matches original slot0 branch controls plus source-kind0/0 and rs2/3 inputs3344/3345/3348/3349. This is only node-flow certification, not actual-view/register capture or queue pointer history. Selector19449, checker43024 and coqchk23132 confirmed live this turn.

Selector19449 completed exit0 Closed. QueueADDOperandHistory compilation77165 launched. PushFlow1762 failed certificate: frontier IDs had source kinds and indices interchanged; actual declarations show3349/3348 UInt1,3345/3344 UInt5. Corrected generator mapping to0/0/2/3 respectively; retry launched. Prior pending paragraph mapping superseded.

PushFlow41883 completed exit0 after corrected field mapping. PushTypes75248 completed exit0. Generated actual52-node PushView and four real register Bindings plus Push semantic wrapper; started View and Bindings compilations, wrapper awaits both. Bindings initial command lacked generator --write-bindings, produced no source; reran with required flag, no existing module overwritten. QueueADDOperandHistory77165, checker43024 and coqchk23132 confirmed live.

Prepared DUTQueueOperandCarry (four actual register carry lemmas, reproducible generator) and DUTQueueOperandCapture (two-view capture wrappers for src1/src2/rs1/rs2). Both await actual Bindings76144 and PushView61066, confirmed live twice this turn; no pending module claimed proved. QueueADDOperandHistory77165 likewise live. Capture retains explicit push frontier and reset premises; pointer progression and decode input transport remain open.

Bindings76144 and PushView61066 completed exit0. Started Push8651 and Carry23259; Capture awaits both. Traced real decoder outputs48465/48464/48461/48460 through eight Sfcnct edges to queue inputs3349/3348/3345/3344 (queue-operand-input-paths.json). Prepared InputWire and launched InputTypes compilation to eliminate direct queue input value premises using already-proved decoder outputs. QueueADDOperandHistory77165 still confirmed live.

Prepared DUTDecodedQueueOperands: four actual decoder outputs composed with eight input connections; awaits InputWire/InputTypes80311. Added DUTQueueOperandPushEvent, compilation71581, which supplies arbitrary frontier words directly from actual store and reduces caller premises to nine fixed push-event fields. Push8651, Carry23259, InputTypes80311, QueueADDOperandHistory77165, checker43024 and coqchk23132 all confirmed live this turn. No pending theorem counted complete.

Final poll: InputTypes80311 and Carry23259 completed exit0 (supersedes prior live entry); started InputWire compilation. Push8651 remains live.

Push8651 completed exit0 Closed for all four actual register next values. Capture compilation36970 launched using completed Push/Carry. PushEvent71581 failed missing ssrfun projection notation; imported ssrfun, retry6926. Prepared DUTQueuePushADDOperands three-linked-view composition: actual push event -> captured queue fields -> tail0 selector -> next ALU operands with all forwarding choices; awaits Capture/Event/QueueADDOperandHistory, not compiled or counted complete. InputWire29809 and checker43024/coqchk23132 confirmed live.

InputWire29809 and QueueADDOperandHistory77165 completed exit0 Closed: all eight actual decoder-to-queue edges and both queue-field-to-next-ALU operand theorems passed. DecodedQueueOperands compiling55818. PushEvent6926 failed membership/Boolean-OR parsing; added explicit membership parentheses, retry19580. Prepared DUTDecodedQueuePushEvent to derive four data event fields from actual decoder, retaining only five explicit queue-control fields in addition to normal decoder frontier. Capture36970/checker43024/coqchk23132 still being polled; no original assertion completion.

Final polling confirmed ADDRawControlChecker43024 exit0; capture36970 and coqchk23132 remain live. Checker aggregate retains explicit control/history premises, so it does not discharge original assertion76.

PushEvent19580 completed exit0 Closed: actual arbitrary frontier values supplied from store with only nine fixed-event conditions. Extracted exact head/tail pointer cones and declaration/driver endpoints: queue-pointer-cones.json, head313 has11nodes/frontier314,1330,1332,1861,2221,2223; tail311 has9nodes/frontier312,1184,1296,1861,1884,1885. This identifies proof obligations to replace future tail0 assumption; no pointer theorem yet. Capture36970 and DecodedQueueOperands55818 remain pending at initial poll, recursivecoqchk23132 confirmed live.

Final poll: Capture36970 and DecodedQueueOperands55818 both exit0. Started DUTQueuePushADDOperands and DUTDecodedQueuePushEvent now that all direct prerequisites passed.

Recursive coqchk23132 completed exit0 for DUTADDOperandHistory and ReferenceRFHoldArchitectural; endpoint hashes recorded in operand-history-reference-hold-kernel-result.json. DecodedQueuePushEvent23032 also exit0. QueuePushADDOperands95591 failed stack overflow during large dependency import; retry2192 raises native stack65536KiB and OCaml64M as previously successful. Started DUTQueueTailHoldFlow25242: actual9-node tail cone, all two-bit current pointers/ready flags/non-flush bits, both valid flags false. Pending certificate, not full pointer invariant.

TailHoldFlow25242 completed exit0 Closed: all two-bit pointer and ready/nonflush-bit combinations checked under no-valid-output/no-flush. TailTypes44771 compiling; TailHoldView prepared with actual9-node membership/equations and derived frontier types. Generated actual tail312 declaration62047/driver64942 split/frame bindings and carry module; bindings compiling. QueuePushADDOperands2192 confirmed live under larger stack. These are conditional pointer-hold components, not arbitrary queue-history invariants.

TailTypes44771 and TailBindings11546 completed exit0. TailHoldView88502 compiling actual9-node/type bridge. Prepared TailHoldRegister deriving original reset-mux register driver from actual node result, and TailHoldCycles combining register next/carry into exact two-view pointer equality. TailCarry compilation launched; Register/Cycles await dependencies. QueuePushADDOperands2192 confirmed live this turn; original assertions unchanged.

TailHoldView88502 completed exit0 Closed; TailHoldRegister2987 compiling actual reset mux next-register semantics. TailCarry9124 and QueuePushADDOperands2192 confirmed live. Added TailStallFlow2779 to generalize no-valid-output hold to no-handshake on both lanes, allowing valid but not-ready stalls with arbitrary pointer/nonflush bits; certificate pending. This broadens usable pointer hold beyond the earlier empty-output case.

TailHoldRegister2987 and TailCarry9124 completed exit0 Closed; TailHoldCycles93654 compiling exact two-view pointer equality. TailStallFlow2779 confirmed live twice, still inside finite Boolean certificate tactic. Prepared TailStallView/Register/Cycles to carry the broader no-handshake condition through actual types/nodes/register semantics; await certificate. QueuePushADDOperands2192 confirmed live. Generated audit unchanged: replacements66262/66304/66306,98 admissions.

TailHoldCycles93654 completed exit0 Closed: actual linked-view tail equality under no-output/no-flush/reset0. Prepared QueueHeldTailADDOperands replacing future tail0 premise with prior tail0/no-output/no-flush frontier via this theorem; awaits QueuePushADDOperands2192 (confirmed live). TailStallFlow2779 confirmed live, not restarted. Started recursive coqchk for TailHoldCycles, DecodedQueuePushEvent and QueueADDOperandHistory; new check pending.

Prepared DUTDecodedQueueADDOperands to compose already-proved decoder-to-event with held-tail queue-to-ALU chain, removing direct push-data premises; awaits QueuePushADDOperands2192 and HeldTail wrapper. Recorded six completed endpoint source/vo hashes in queue-operand-contract-validation.json, explicitly pending recursive check52010. TailStallFlow2779, QueuePushADDOperands2192, coqchk52010 all confirmed live this turn; none restarted or counted complete.

Traced queue control inputs to actual expressions (queue-control-input-paths.json):2221 follows four Sfcnct edges from constant-false48346;1884 follows two edges from constant-false8175. Prepared QueueConstantControlWire and launched ConstantControlTypes37057 to prove both values from actual view without premises. This can eliminate redundant control assumptions after compilation; not yet claimed proved. TailStallFlow2779, QueuePushADDOperands2192 and coqchk52010 all confirmed live.

Prepared DUTDecodedQueueSingleLaneEvent removing explicit2221=false premise via actual constant-control proof, retaining decoder frontier/head/ready/active-lane validity. It awaits ConstantControlWire; not compiled. ConstantControlTypes37057, TailStallFlow2779, QueuePushADDOperands2192, recursivecheck52010 all confirmed live this turn; no restarts or new pass claims.

Final poll ConstantControlTypes37057 exit0; launched ConstantControlWire compilation after prerequisite success.

QueuePushADDOperands2192 completed exit0 Closed after native/OCaml stack increase: three actual linked views, push event/reset0/futuretail0/capture/forward flags -> both real ALU operands from prior EX/WB/RF values. Started QueueHeldTailADDOperands70890 with same stack settings to remove futuretail0 premise via proved pointer hold. Recorded completed endpoint hashes; explicitly outside running recursivecheck52010 scope. ConstantControlWire66333, TailStallFlow2779, recursivecheck52010 confirmed live.

ConstantControlWire66333 stopped on lexer token tauto.} in generated local proof blocks; inserted required whitespace and retry38535 launched. No semantic or theorem-premise changes. TailStallFlow2779, HeldTailADDOperands70890, recursivecheck52010 all confirmed live; retained existing jobs without restarting.

Extracted actual12-node ready cone (queue-ready-cone.json), frontier only head314/tail312 and inputvalid2221/2223. Started QueueReadyFlow10172: equal two-bit head/tail implies both ready nodes1331/1329 true, all pointer/inputvalid combinations. This will replace direct ready premises after actual-view/wire integration; certificate pending. ConstantControlWire38535, TailStallFlow2779, HeldTailADDOperands70890, recursivecheck52010 all confirmed live.

ConstantControlWire38535 completed exit0 Closed for2221=false and1884=false from actual view only. SingleLaneEvent44313 compiling to remove2221 premise. ReadyFlow10172 failed unconstrained list element type in frontier definition; annotated four parameters bool, retry28031. Prepared ReadyView actual12-node bridge and launched ReadyTypes25789 (four source types plus two destinationready types). TailStallFlow2779/HeldTail70890/coqchk52010 confirmed live.

ReadyFlow28031 completed exit0 Closed for all equal-pointer/input-valid combinations. Prepared ReadyWire for actual connections64540/64541 and ReadyContract to lift certified nodes to actual ready ports1332/1330. Awaiting ReadyTypes25789 before actual-view and wire compilation. SingleLaneEvent44313, TailStallFlow2779, HeldTail70890, recursivecheck52010 confirmed live.

Final poll ReadyTypes25789 exit0; launched ReadyView and ReadyWire compilations.

Prepared DUTDecodedQueueReadyEvent: actual normal ADD decoder frontier, head314=tail312=0 and active inputvalid2223=true derive complete operand push event; ready values and inactive lane2221 are derived, not premises. Awaits ReadyContract and SingleLaneEvent44313; not compiled. ReadyView20813, ReadyWire42513, SingleLaneEvent44313, TailStallFlow2779, HeldTail70890 and recursivecheck52010 confirmed live this turn.

ReadyView20813, ReadyWire42513 and SingleLaneEvent44313 completed exit0 Closed. Started ReadyContract compilation. Recursive coqchk52010 completed exit0 for TailHoldCycles/DecodedQueuePushEvent/QueueADDOperandHistory; exact scope and endpoint hashes in queue-tail-decode-history-kernel-result.json. This does not cover later QueuePushADDOperands or unfinished held-tail/decoded aggregates. TailStallFlow2779 and HeldTail70890 confirmed live.

ReadyContract91295 completed exit0 Closed: actual equal two-bit queue pointers and arbitrary Boolean inputvalid imply real ready ports1332/1330=true. Started DecodedQueueReadyEvent compilation to replace direct ready and inactive-lane premises with actual pointer/decoder facts. TailStallFlow2779 and HeldTail70890 confirmed live.

Strengthened prepared DecodedQueueADDOperands by removing explicit ready1332/1330 and inactivevalid2221 premises, using DecodedQueueReadyEvent and deriving oldtail0 from existing tail-frontier facts. Statement/proof source updated; still awaiting prerequisites78439/70890, not compiled. Both and TailStallFlow2779 confirmed live this turn.

Verified waiting on ReadyEvent78439, HeldTail70890 and TailStallFlow2779, all handles live. Started recursive coqchk for newly completed QueuePushADDOperands/QueueReadyContract/DecodedQueueSingleLaneEvent, which were outside previous successful check scope. No completed result yet. Sandbox ps only exposes its own namespace, so process handles remain authoritative for liveness; no restart based on silent logs.

DecodedQueueReadyEvent78439 and QueueHeldTailADDOperands70890 completed exit0 Closed. Thus actual decoder/headtail0/valid derives push event with ready/inactive-lane assumptions discharged, and actual tail hold replaces futuretail0 in three-view operand theorem. Started strengthened DecodedQueueADDOperands with raised stack, combining both completed contracts. TailStallFlow2779 and recursivecheck25840 remain live. Original assertion76 remains open due control/history/reference alignment and all-execution coverage.

Added QueueADDControlHistory55552 compiling with raised stack: reuses existing five-field QueueSlot0Branch plus IssueControl/Instruction captures to derive EXU func/FU/rd/raw-wen/instruction in third actual view from prior slot0 push event/reset/futuretail0/capture. No duplicate low-level proof and no direct EXU-control premises. Operand aggregate44146, stall2779 and recursivecheck25840 confirmed live. Control-event decode transport and all-run history still open.

QueueADDControlHistory55552 failed missing DUTQueueSlot0Branch.vo (source exists but aggregate had not been compiled). Audited direct dependencies of Slot0Branch/AddIssueCapture/IssueInstructionContract: all .vo present. Started Slot0Branch compilation with raised stack; control aggregate not claimed complete and will retry only after prerequisite passes. This corrects any interpretation that existing Branch source was already validated. Operand44146/stall2779/recursive25840 confirmed live.

Traced five queue control/instruction inputs3346/3347/3342/3343/3388 to decoder outputs48462/48463/48458/48459 and instruction48390 (queue-control-payload-input-paths.json). Prepared QueueControlInputWire11 actual edges; QueueControlInputTypes83849 compiling. All instruction transport endpoints are actualUInt64, verified declarations. This closes control payload transport after compilation; source decode facts already exist. Slot0Branch46987/Operand44146/Stall2779/coqchk25840 confirmed live.

Prepared DecodedQueueControlInputs combining existing actual ADD decoder output theorem with eleven pending control-input wires; instruction3388 comes from decoder frontier48390 through actual64-bit wires. No direct queue payload premises remain in its statement. Awaits ControlInputWire/Types83849. Slot0Branch46987/Operand44146/Stall2779/coqchk25840 confirmed live, no completed result this turn.

ControlInputTypes83849 completed exit0 Closed; started actual11-edge ControlInputWire compilation. Slot0Branch46987, decodedoperand44146, stall2779, recursivecheck25840 confirmed live. No inferred completion from silent logs.

Prepared DecodedQueueControlEvent combining pending control-input transport with proved ready/constant wiring: normal decoder frontier, headtail0 and activevalid suffice for original five-field port0_add_event. No ready/inactive/payload premises retained. Awaiting Slot0Branch46987 and ControlInputWire15169->DecodedQueueControlInputs before compilation. All running handles15169/46987/44146/2779/25840 confirmed live.

ControlInputWire15169 completed exit0; started DecodedQueueControlInputs compilation combining actual decoded control values and full instruction input. Slot0Branch46987 progressed through dependency import, still live; decodedoperand44146/stall2779/coqchk25840 also confirmed live. Generated-only-line audit remains3allowed replacements/98admissions.

Prepared DecodedQueueControlHistory to combine actual decode/control event and proved tail hold with pending queue control capture, eliminating direct queue payload/ready/inactive-lane/futuretail0 premises. Still requires initial head0, tail-hold frontier, valid/reset/capture. Awaits ControlEvent and ControlHistory prerequisites; not compiled. All five running handles37894/46987/44146/2779/25840 confirmed live.

DecodedQueueControlInputs37894 completed exit0: all five real queue control/instruction inputs derived from normal decoder frontier. ControlEvent awaits Slot0Branch46987, whose log progressed into actual branch proof (not just imports); handle live. DecodedOperands44146/Stall2779/coqchk25840 also confirmed live.

Fixed stale Slot0Branch generator membership/Boolean-OR parentheses to match the already corrected .v source; Python syntax checked without regenerating or touching source currently compiling46987. This prevents reintroducing the parser bug on regeneration. Handles46987/44146/2779/25840 all confirmed live; no new theorem completion.

Recursive coqchk25840 completed exit0 for QueuePushADDOperands, QueueReadyContract and DecodedQueueSingleLaneEvent. Exact endpoint hashes and scope recorded in queue-push-ready-single-lane-kernel-result.json; no broader assertion coverage implied. Remaining live jobs Slot0Branch46987/DecodedOperands44146/StallFlow2779 confirmed this turn.

Added FieldValueFacts (standard-library-only) and compiled exit0 in0.066s: generic Forall cons/lookup for typed payload triples avoids inversion/reduction of concrete payloads. Intended replacement for costly concrete-field inversion patterns; no claim that root cause is confirmed and no edits/restarts of active Slot0Branch46987. Other active44146/2779 also confirmed live.

Updated uncompiled DecodedQueueControlEvent to use verified FieldValueFacts Forall construction/lookup for ten fixed event fields, avoiding concrete instruction-value inversion. Theorem statement unchanged; pending prerequisite Slot0Branch. Active sources/jobs46987/44146/2779 untouched and confirmed live.

DecodedQueueADDOperands44146 log now completed dependency import in1776.233s (1712.488s user CPU); still live. This is measured import cost, not proof completion. Slot0Branch46987 and TailStallFlow2779 also confirmed live. No restart or source mutation of active jobs.

Final poll DecodedQueueADDOperands44146 completed exit0. Actual decoder/head0/activevalid/reset/tail-hold/capture/forward flags now imply both third-view ALU operands; ready/inactive-lane/queue-field/futuretail assumptions discharged. Architectural operand alignment and general execution coverage still open; original count unchanged.

Started recursivecoqchk73696 for completed DecodedQueueADDOperands. Added Slot0PayloadFacts8542: exact five-field payload statement from actual O.slot0_payload_fields, proved by generic Forall facts rather than concrete equality inversion. This is an independently checked candidate replacement for the specific slow tactic in live Slot0Branch46987; original job/source untouched pending evidence. Stall2779 remains live.

Slot0PayloadFacts8542 completed exit0 Closed, proof steps milliseconds, exact same actual five-field statement. Based on verified replacement (not timeout alone), interrupted old Slot0Branch46987 via Ctrl-C, confirmed exit130; replaced concrete-value inversion with proved payload lemma in source and generator. Restarting branch against this concrete proof change; scope/premises unchanged.

TailStallCertificate67290 completed exit0 Closed with exact original statement; avoids unrestricted cbn of evaluator, eliminates impossible handshake cases first then vm_compute (0.264s tactic,0.155s Qed). On this verified proof improvement, interrupted old StallFlow2779 exit130 and changed Flow to re-export/use the checked certificate; premises unchanged. Recompiling Flow, not restarting merely due elapsed time.

Optimized TailStallFlow29464 completed exit0 Closed with checked no-handshake certificate. Started TailStallView to connect same condition to actual9-node equations and actual types; Register/Cycles prepared and await View. Optimized Slot0Branch50291 and recursiveDecodedOperands73696 confirmed live.

TailStallView68585 completed exit0 Closed: actual view/types/nine node equations establish tail-next node hold under no handshake on both lanes, arbitrary valid/ready and nonflush bits. Started TailStallRegister compilation to derive original register update. Optimized Slot0Branch50291 and DecodedOperandscoqchk73696 confirmed live.
