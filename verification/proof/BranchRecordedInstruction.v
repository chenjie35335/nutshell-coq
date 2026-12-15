From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceSLLWGuardExclusion EXFunctionJointHistory.
From NutProof Require ReferenceBranchSelection ReferenceBranchInstructionFields.
From NutProof Require MscratchInstructionFields.
Module BranchRecordedInstruction.








Theorem actual_word choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)owner issue:
 stores owner=Some issue ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=low 32(Store.acc 8378%num issue).
Proof.
 move=>At Slot.
 have[words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have[_[_ Instructions]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Instruction:=Instructions owner Slot. rewrite(Projection owner)At in Instruction.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Instruction.
 change(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=MscratchInstructionFields.MscratchInstructionFields.checker_expression(Store.acc 8378%num issue))in Instruction.
 by rewrite MscratchInstructionFields.MscratchInstructionFields.checker_expression_low ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:32<=64))in Instruction.
Qed.
Theorem actual_pattern choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)owner issue n:
 n<6 ->stores owner=Some issue ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 is_zero(Store.acc(ReferenceBranchSelection.ReferenceBranchSelection.guard n)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->BranchInstruction.BranchInstruction.branch_pattern n(Store.acc 8378%num issue).
Proof.
 move=>Bound At Slot Active.
 have Word:=actual_word choices k states tokens stores History view owner issue At Slot.
 have[Valid[Original Decode]]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction view n Bound Active.
 have Match:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern(ReferenceBranchSelection.ReferenceBranchSelection.row n)view(ReferenceBranchSelection.ReferenceBranchSelection.member n Bound)Active.
 rewrite(ReferenceBranchSelection.ReferenceBranchSelection.mask n Bound)(ReferenceBranchSelection.ReferenceBranchSelection.literal n Bound)Decode Word !(low_low _ (leqnn 32))in Match.
 exact Match.
Qed.
Print Assumptions actual_pattern.
End BranchRecordedInstruction.
