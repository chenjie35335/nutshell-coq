From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MInstructionActualRequest DUTUnsignedWordSelectedResult UnsignedWordResultAgreement DUTUnsignedWordInputs MDUDividerUnsignedWordCapture MDUDividerAllOutputMagnitudes MDUDividerCompletionOwner MDUMultiplierOutputSelection MDUFunctionalCompletion MDULaunchOwner MDUMultiplierRecordedControl MThreeViewLocalOperands MInstructionThreeViewFunctionFromFU ReferenceREMUWActualArithmetic.
Module REMUWThreeViewActualResult.







Theorem actual_result choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)middle_states reference_inputs reference_states)owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store middle))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state middle)) ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 is_zero(Store.acc(ReferenceMInstructionFields.ReferenceMInstructionFields.guard MInstructionFamilyDecode.MInstructionFamilyDecode.OpREMUW)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 Store.acc 7879%num(ActualRegisterLane.ActualRegisterLane.lane_store middle)=from_nat 3 2 ->
 Store.acc 41693%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=Store.acc(ReferenceMInstructionFields.ReferenceMInstructionFields.data MInstructionFamilyDecode.MInstructionFamilyDecode.OpREMUW)(ActualRegisterLane.ActualRegisterLane.lane_store reference).
Proof.
 move=>History EvalMiddle EvalReference Previous Owner Active WBFU.
 have Request:=MInstructionActualRequest.MInstructionActualRequest.actual_request choices cycle previous inputs states middle_inputs middle_states reference_inputs reference_states dut middle reference tokens stores owner MInstructionFamilyDecode.MInstructionFamilyDecode.OpREMUW History Owner Active WBFU.
 have Function:=MInstructionThreeViewFunctionFromFU.MInstructionThreeViewFunctionFromFU.actual_mdu_function choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states dut middle reference MInstructionFamilyDecode.MInstructionFamilyDecode.OpREMUW owner History EvalMiddle EvalReference Owner Active WBFU.
 have Div:Store.acc 44382%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=[::true].
 { rewrite(MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.actual_is_div dut)Function. reflexivity. }
 have[Valid _]:=ReferenceMInstructionFields.ReferenceMInstructionFields.active_instruction reference MInstructionFamilyDecode.MInstructionFamilyDecode.OpREMUW Active.
 have Enc:=CSRResetBubbles.CSRResetBubbles.checker_valid_three_views choices _ _ _ _ _ _ _ _ _ _ dut middle reference.
 have Consume:is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))=false.
 { case E:(is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)));last reflexivity.
   rewrite Enc E /= !andbF in Valid. discriminate Valid. }
 have[FU _]:=MDULaunchOwner.MDULaunchOwner.active_input_live_fu dut Request.
 have Live:=MDUMultiplierRecordedControl.MDUMultiplierRecordedControl.slot_live choices cycle states tokens stores previous inputs owner dut History Owner.
 have[completed Fit]:=MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.bit_of_fit(Store.acc 44407%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)).
 have Out:Store.acc 41740%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=[::completed]by rewrite(MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.output_port dut)Fit.
 have Completion:=MDUFunctionalCompletion.MDUFunctionalCompletion.mdu_completion_boolean dut completed FU Live Out.
 have Output:is_zero(Store.acc 41740%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))=false.
 { rewrite Out. destruct completed;first reflexivity. rewrite Completion in Consume. discriminate Consume. }
 have[current Ghost]:=MDUDividerRequestGhost.MDUDividerRequestGhost.from_origin choices cycle states tokens stores History.
 have[Unit _]:=MDUDividerCompletionOwner.MDUDividerCompletionOwner.current_completed_route choices cycle states tokens stores current previous inputs dut Ghost Request Div Output.
 have[req[Current Rest]]:=MDUDividerCompletionOwner.MDUDividerCompletionOwner.same_current_receipt choices cycle states tokens stores current previous inputs dut Ghost Request Div Output.
 have[Left Right]:=MThreeViewLocalOperands.MThreeViewLocalOperands.actual_three_view_operands choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states dut middle reference MInstructionFamilyDecode.MInstructionFamilyDecode.OpREMUW owner History EvalMiddle EvalReference Previous Owner Active WBFU.
 have[PortA PortB]:=DUTUnsignedWordInputs.DUTUnsignedWordInputs.formatted_inputs dut 15 ltac:(cbn[List.In];tauto)Function.
 have[_[_[MagnitudeA MagnitudeB]]]:=MDUDividerUnsignedWordCapture.MDUDividerUnsignedWordCapture.same_receipt_unsigned_word choices cycle states tokens stores current previous inputs dut req 15 Ghost Current ltac:(cbn[List.In];tauto)Function.
 rewrite PortA to_Zpos_zext Left in MagnitudeA.
 rewrite PortB to_Zpos_zext Right in MagnitudeB.
 have Values:=MDUDividerAllOutputMagnitudes.MDUDividerAllOutputMagnitudes.actual_value choices cycle states tokens stores current previous inputs dut req Ghost Current Unit.
 have Selected:=DUTUnsignedWordSelectedResult.DUTUnsignedWordSelectedResult.remainder choices cycle states tokens stores current previous inputs dut req Ghost Current Function.
 cbn[ReferenceMInstructionFields.ReferenceMInstructionFields.data]. rewrite Selected(ReferenceREMUWActualArithmetic.ReferenceREMUWActualArithmetic.actual_value reference).
 apply UnsignedWordResultAgreement.UnsignedWordResultAgreement.remainder.
 rewrite (proj2 Values)MagnitudeA MagnitudeB.
 reflexivity.
Qed.
Print Assumptions actual_result.
End REMUWThreeViewActualResult.
