From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceBranchSelection BranchRecordedOperands ReferenceBranchInstructionFields EXRecordedALUOperands EXFunctionFUHistory ADDIThreeViewLocalOperands RFPhaseDirectReadBridge EXWBCheckerOrderedHistory EXFunctionHistoryRaw.
From NutProof Require BranchRecordedFunction EXFunctionPacketOrigin BranchThreeViewTakenAgreement.
From NutProof Require BranchRecordedInstruction BranchRecordedImmediate EXRecordedBranchImmediate ReferenceBranchImmediate.
From NutProof Require BranchALUInputSources.
Module BranchThreeViewInstruction.









Theorem actual_sources choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)middle_states reference_inputs reference_states)owner n:
 n<6 ->EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 is_zero(Store.acc(ReferenceBranchSelection.ReferenceBranchSelection.guard n)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 exists issue,stores owner=Some issue /\
 BranchInstruction.BranchInstruction.branch_pattern n(Store.acc 8378%num issue) /\
 Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8378%num issue) /\
 Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store reference)=low 32(Store.acc 8378%num issue).
Proof.
 move=>Bound History EvalMiddle EvalReference Owner Active.
 have[Valid _]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction reference n Bound Active.
 have[issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store choices cycle states tokens stores History owner Owner.
 pose middle_tokens:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store dut)tokens.
 pose middle_stores:=EXFunctionHistory.EXFunctionHistory.record_issue cycle(ActualRegisterLane.ActualRegisterLane.lane_store dut)stores.
 pose reference_tokens:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)middle_tokens.
 pose reference_stores:=EXFunctionHistory.EXFunctionHistory.record_issue cycle.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)middle_stores.
 have MiddleHistory:EXFunctionHistory.EXFunctionHistory.origin_history choices cycle.+1 middle_states middle_tokens middle_stores:=EXFunctionHistory.EXFunctionHistory.origin_next choices cycle previous inputs states middle_inputs middle_states tokens stores dut middle History EvalMiddle.
 have ReferenceHistory:EXFunctionHistory.EXFunctionHistory.origin_history choices cycle.+2 reference_states reference_tokens reference_stores:=EXFunctionHistory.EXFunctionHistory.origin_next choices cycle.+1 states middle_inputs middle_states reference_inputs reference_states middle_tokens middle_stores middle reference MiddleHistory EvalReference.
 have Checker:EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token reference_tokens=Some owner:=ADDIThreeViewLocalOperands.ADDIThreeViewLocalOperands.checker_owner_from_valid choices cycle previous inputs states middle_inputs middle_states reference_inputs reference_states dut middle reference tokens owner Owner Valid.
 have[last[_[TokenBound _]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices cycle states tokens(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices cycle states tokens stores History).
 have Earlier:Nat.lt owner cycle by rewrite Owner /EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.bounded in TokenBound.
 have ReferenceAt:reference_stores owner=Some issue.
 { unfold reference_stores,middle_stores. rewrite(ADDIThreeViewLocalOperands.ADDIThreeViewLocalOperands.record_before cycle.+1 _ _ owner ltac:(lia))(ADDIThreeViewLocalOperands.ADDIThreeViewLocalOperands.record_before cycle _ _ owner Earlier). exact At. }
 have Pattern:=BranchRecordedInstruction.BranchRecordedInstruction.actual_pattern choices cycle.+2 reference_states reference_tokens reference_stores ReferenceHistory reference owner issue n Bound ReferenceAt Checker Active.
 have RefWord:=BranchRecordedInstruction.BranchRecordedInstruction.actual_word choices cycle.+2 reference_states reference_tokens reference_stores ReferenceHistory reference owner issue ReferenceAt Checker.
 have[words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices cycle states tokens stores History.
 have[EX _]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices cycle states tokens words Words _(ActualFlatEdgeView.ActualFlatEdgeView.view_root dut).
 have Word:=EX owner Owner. rewrite(Projection owner)At in Word. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Word.
 exists issue. exact(conj At(conj Pattern(conj Word RefWord))).
Qed.
Theorem actual_instruction_low2 choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)middle_states reference_inputs reference_states)owner n:
 n<6 ->EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 is_zero(Store.acc(ReferenceBranchSelection.ReferenceBranchSelection.guard n)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 extract 1 0(Store.acc 41615%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))=ones 2.
Proof.
 move=>Bound History EvalMiddle EvalReference Owner Active.
 have[issue[At[Pattern[Word RefWord]]]]:=actual_sources choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states dut middle reference owner n Bound History EvalMiddle EvalReference Owner Active.
 rewrite(BranchALUInputSources.BranchALUInputSources.instruction dut)Word ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero 1 _)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:2<=64)).
 exact(DUTBranchSelectedOperands.DUTBranchSelectedOperands.pattern_low2 n _ Bound Pattern).
Qed.
Print Assumptions actual_instruction_low2.
End BranchThreeViewInstruction.
