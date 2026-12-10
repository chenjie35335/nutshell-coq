From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MInstructionActualRequest DUTDIVActualValue MDUDividerCompletionOwner MDUMultiplierOutputSelection MDUFunctionalCompletion MDULaunchOwner MDUMultiplierRecordedControl MThreeViewLocalOperands MInstructionThreeViewFunctionFromFU ReferenceDIVActualGuard.
Module DIVThreeViewActualResult.
Module R:=ReferenceDIVOverflowCompatibility.ReferenceDIVOverflowCompatibility.
Module C:=MInstructionActualRequest.MInstructionActualRequest.
Module D:=MInstructionFamilyDecode.MInstructionFamilyDecode.
Module G:=MDUDividerRequestGhost.MDUDividerRequestGhost.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module F:=ReferenceMInstructionFields.ReferenceMInstructionFields.
Theorem actual_result choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states
 (dut:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)
 (middle:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)middle_states reference_inputs reference_states)owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 (is_zero(Store.acc 1297%num(L.lane_store middle))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(V.view_state middle)) ->
 T.ex_token tokens=Some owner ->
 is_zero(Store.acc(F.guard D.OpDIV)(L.lane_store reference))=false ->
 Store.acc 7879%num(L.lane_store middle)=from_nat 3 2 ->
 R.exceptional_pair(Store.acc 20102%num(L.lane_store reference))(Store.acc 22466%num(L.lane_store reference))=false ->
 Store.acc 41693%num(L.lane_store dut)=Store.acc(F.data D.OpDIV)(L.lane_store reference).
Proof.
 move=>History EvalMiddle EvalReference Previous Owner Active WBFU Compatible.
 have Request:=C.actual_request choices cycle previous inputs states middle_inputs middle_states reference_inputs reference_states dut middle reference tokens stores owner D.OpDIV History Owner Active WBFU.
 have Function:=MInstructionThreeViewFunctionFromFU.MInstructionThreeViewFunctionFromFU.actual_mdu_function choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states dut middle reference D.OpDIV owner History EvalMiddle EvalReference Owner Active WBFU.
 have Div:Store.acc 44382%num(L.lane_store dut)=[::true].
 { rewrite(MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.actual_is_div dut)Function. reflexivity. }
 have[Valid _]:=F.active_instruction reference D.OpDIV Active.
 have Enc:=CSRResetBubbles.CSRResetBubbles.checker_valid_three_views choices _ _ _ _ _ _ _ _ _ _ dut middle reference.
 have Consume:is_zero(Store.acc 8256%num(L.lane_store dut))=false.
 { case E:(is_zero(Store.acc 8256%num(L.lane_store dut)));last reflexivity.
   rewrite Enc E /= !andbF in Valid. discriminate Valid. }
 have[FU _]:=MDULaunchOwner.MDULaunchOwner.active_input_live_fu dut Request.
 have Live:=MDUMultiplierRecordedControl.MDUMultiplierRecordedControl.slot_live choices cycle states tokens stores previous inputs owner dut History Owner.
 have[completed Fit]:=MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.bit_of_fit(Store.acc 44407%num(L.lane_store dut)).
 have Out:Store.acc 41740%num(L.lane_store dut)=[::completed]by rewrite(MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.output_port dut)Fit.
 have Completion:=MDUFunctionalCompletion.MDUFunctionalCompletion.mdu_completion_boolean dut completed FU Live Out.
 have Output:is_zero(Store.acc 41740%num(L.lane_store dut))=false.
 { rewrite Out. destruct completed;first reflexivity. rewrite Completion in Consume. discriminate Consume. }
 have[current Ghost]:=G.from_origin choices cycle states tokens stores History.
 have[Unit _]:=MDUDividerCompletionOwner.MDUDividerCompletionOwner.current_completed_route choices cycle states tokens stores current previous inputs dut Ghost Request Div Output.
 have[req[Current Rest]]:=MDUDividerCompletionOwner.MDUDividerCompletionOwner.same_current_receipt choices cycle states tokens stores current previous inputs dut Ghost Request Div Output.
 have[Left Right]:=MThreeViewLocalOperands.MThreeViewLocalOperands.actual_three_view_operands choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states dut middle reference D.OpDIV owner History EvalMiddle EvalReference Previous Owner Active WBFU.
 have Result:=DUTDIVActualValue.DUTDIVActualValue.actual_value choices cycle states tokens stores current previous inputs dut req Ghost Current Function Unit.
 cbn[F.data]. rewrite Result(ReferenceDIVActualGuard.ReferenceDIVActualGuard.actual_value_outside_exact_pair reference Compatible)Left Right.
 reflexivity.
Qed.
Print Assumptions actual_result.
End DIVThreeViewActualResult.
