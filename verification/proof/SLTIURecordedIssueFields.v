From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require SLTIUSelectedSourceFields SLTIUInstructionClassDecode SLTUFunctionFaultClear CSRProofSupportMscratchCapturedIssue RecordedIssueRightFields CSRRegisterSourceKindRoute MscratchInstructionFields.
Module SLTIURecordedIssueFields.




Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env.
Theorem same_owner_left_fields choices cycle states tokens stores previous inputs
 (dut:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 Store.acc 41539%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 7 3 ->
 NutProof.SLTIUInstructionClassDecode.SLTIUInstructionClassDecode.pattern(Store.acc 7678%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)) ->
 exists issue,stores owner=Some issue /\
 Store.acc 8103%num issue=[::false] /\
 Store.acc 8099%num issue=extract 19 15(Store.acc 7678%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)).
Proof.
 move=>History Owner Operation Pattern.
 have[issue[enqueue[second[source[At[Issue[Earlier[Capture[Word[Function[Kind Index]]]]]]]]]]]:=
 CSRProofSupportMscratchCapturedIssue.CSRProofSupportMscratchCapturedIssue.same_history_captured_source choices cycle states tokens stores previous inputs dut owner History Owner.
 rewrite Word in Pattern. apply(proj1(SLTIUSelectedSourceFields.SLTIUSelectedSourceFields.pattern_fit _))in Pattern.
 rewrite Operation in Function.
 destruct Capture as[older[samples[past[prior[capture[Prefix[Same[position[Position Event]]]]]]]]]. subst source.
 have FunctionSource:LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc(CSRRegisterSourceKindRoute.CSRRegisterSourceKindRoute.input_id second)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store capture))=from_nat 7 3 by symmetry;exact Function.
 rewrite(CSRRegisterSourceKindRoute.CSRRegisterSourceKindRoute.fitted_input_function capture second)in FunctionSource.
 have PatternSource:NutProof.SLTIUInstructionClassDecode.SLTIUInstructionClassDecode.pattern(Store.acc(DUTRawRegisterSource.DUTRawRegisterSource.instruction second)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store capture))by exact Pattern.
 have Clear:=SLTUFunctionFaultClear.SLTUFunctionFaultClear.selected_comparison_fault_clear capture second FunctionSource.
 have Class:=NutProof.SLTIUInstructionClassDecode.SLTIUInstructionClassDecode.actual_class capture second PatternSource Clear.
 have ActualKind:NutProof.DUTRawSourceKinds.DUTRawSourceKinds.kind1 second(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store capture)=false.
 { rewrite /NutProof.DUTRawSourceKinds.DUTRawSourceKinds.kind1 Class /SourceKindTableSemantics.SourceKindTableSemantics.pc_source. by rewrite andbF. }
 have [ActualIndex _]:=SLTIUSelectedSourceFields.SLTIUSelectedSourceFields.actual_source_fields capture second PatternSource FunctionSource.
 rewrite ActualKind in Kind. rewrite ActualIndex in Index.
 exists issue. split;first exact At. split;first exact Kind.
 rewrite Index Word /DUTRawRegisterSource.DUTRawRegisterSource.instruction_word
 (MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 19 15(Logic.eq_refl true)).
 exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _(size_extract 19 15 _)).
Qed.
Print Assumptions same_owner_left_fields.
End SLTIURecordedIssueFields.
