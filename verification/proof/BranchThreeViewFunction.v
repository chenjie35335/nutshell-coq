From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceBranchSelection BranchRecordedOperands ReferenceBranchInstructionFields EXRecordedALUOperands EXFunctionFUHistory ADDIThreeViewLocalOperands RFPhaseDirectReadBridge EXWBCheckerOrderedHistory EXFunctionHistoryRaw.
From NutProof Require BranchRecordedFunction EXFunctionPacketOrigin BranchThreeViewTakenAgreement.
Module BranchThreeViewFunction.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module H:=EXFunctionHistory.EXFunctionHistory.
Module O:=ADDIThreeViewLocalOperands.ADDIThreeViewLocalOperands.
Module RF:=RFPhaseCorrespondence.RFPhaseCorrespondence.
Theorem actual_function choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states
 (dut:V.edge_view choices(F.Cycle cycle)previous inputs states)
 (middle:V.edge_view choices(F.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:V.edge_view choices(F.Cycle cycle.+2)middle_states reference_inputs reference_states)owner n:
 n<6 ->H.origin_history choices cycle states tokens stores ->
 R.eval_module choices(F.Cycle cycle.+1)1[::lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 R.eval_module choices(F.Cycle cycle.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 T.ex_token tokens=Some owner ->Store.acc 7967%num(A.lane_store dut)=from_nat 3 0 ->
 is_zero(Store.acc(ReferenceBranchSelection.ReferenceBranchSelection.guard n)(A.lane_store reference))=false ->
 Store.acc 41617%num(A.lane_store dut)=from_nat 7(DUTBranchResolvedTarget.DUTBranchResolvedTarget.function_code n).
Proof.
 move=>Bound History EvalMiddle EvalReference Owner Unit Active.
 have[Valid _]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction reference n Bound Active.
 have[issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store choices cycle states tokens stores History owner Owner.
 have RecordedFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu choices cycle states tokens stores History _(V.view_root dut)owner Owner.
 rewrite At in RecordedFU. cbn[H.field_value]in RecordedFU.
 have IssueUnit:C.fit(Fuint 3)(Store.acc 8337%num issue)=from_nat 3 0 by rewrite -RecordedFU Unit.
 pose middle_tokens:=T.advance_tokens cycle(A.lane_store dut)tokens.
 pose middle_stores:=H.record_issue cycle(A.lane_store dut)stores.
 pose reference_tokens:=T.advance_tokens cycle.+1(A.lane_store middle)middle_tokens.
 pose reference_stores:=H.record_issue cycle.+1(A.lane_store middle)middle_stores.
 have MiddleHistory:H.origin_history choices cycle.+1 middle_states middle_tokens middle_stores:=H.origin_next choices cycle previous inputs states middle_inputs middle_states tokens stores dut middle History EvalMiddle.
 have ReferenceHistory:H.origin_history choices cycle.+2 reference_states reference_tokens reference_stores:=H.origin_next choices cycle.+1 states middle_inputs middle_states reference_inputs reference_states middle_tokens middle_stores middle reference MiddleHistory EvalReference.
 have Checker:T.checker_token reference_tokens=Some owner:=O.checker_owner_from_valid choices cycle previous inputs states middle_inputs middle_states reference_inputs reference_states dut middle reference tokens owner Owner Valid.
 have[last[_[TokenBound _]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices cycle states tokens(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices cycle states tokens stores History).
 have Earlier:Nat.lt owner cycle by rewrite Owner /EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.bounded in TokenBound.
 have ReferenceAt:reference_stores owner=Some issue.
 { unfold reference_stores,middle_stores. rewrite(O.record_before cycle.+1 _ _ owner ltac:(lia))(O.record_before cycle _ _ owner Earlier). exact At. }
 have Fn:=BranchRecordedFunction.BranchRecordedFunction.actual_recorded_function choices cycle.+2 reference_states reference_tokens reference_stores ReferenceHistory reference owner issue n Bound ReferenceAt Checker Active IssueUnit.
 have Current:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_function_correspondence choices cycle states tokens stores History _(V.view_root dut)owner Owner.
 rewrite At in Current. cbn[H.field_value]in Current.
 rewrite Current Fn. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. exact(size_from_nat 7 _).
Qed.
Theorem normal_taken_agreement choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states
 (dut:V.edge_view choices(F.Cycle cycle)previous inputs states)
 (middle:V.edge_view choices(F.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:V.edge_view choices(F.Cycle cycle.+2)middle_states reference_inputs reference_states)owner n:
 n<6 ->H.origin_history choices cycle states tokens stores ->
 R.eval_module choices(F.Cycle cycle.+1)1[::lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 R.eval_module choices(F.Cycle cycle.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 (is_zero(Store.acc 1297%num(A.lane_store middle))=true ->RF.state_relation(V.view_state middle)) ->
 T.ex_token tokens=Some owner ->Store.acc 7967%num(A.lane_store dut)=from_nat 3 0 ->
 is_zero(Store.acc(ReferenceBranchSelection.ReferenceBranchSelection.guard n)(A.lane_store reference))=false ->
 Store.acc 45573%num(A.lane_store dut)=
 Store.acc(ReferenceBranchActualComparison.ReferenceBranchActualComparison.taken_node n)(A.lane_store reference).
Proof.
 move=>Bound History EvalMiddle EvalReference Previous Owner Unit Active.
 have Function:=actual_function choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states dut middle reference owner n Bound History EvalMiddle EvalReference Owner Unit Active.
 exact(BranchThreeViewTakenAgreement.BranchThreeViewTakenAgreement.actual_taken_agreement choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states dut middle reference owner n Bound History EvalMiddle EvalReference Previous Owner Unit Active Function).
Qed.
Print Assumptions normal_taken_agreement.
End BranchThreeViewFunction.
