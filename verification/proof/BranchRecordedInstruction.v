From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require RecordedIssueImmediateFunction CheckerIssueDecodedOperands DUTBitwiseImmediateI ReferenceSLLWGuardExclusion DUTDecodedInstructionSources DUTRawRegisterSource DUTRawSourceKinds DUTIssueSelectedOperands.
From NutProof Require DUTBranchSelectedOperands ReferenceBranchSelection ReferenceBranchInstructionFields ReferenceBranchSourceIndices.
From NutProof Require MscratchInstructionFields.
Module BranchRecordedInstruction.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module S:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.
Module R:=DUTRawRegisterSource.DUTRawRegisterSource.
Module B:=BranchInstruction.BranchInstruction.
Module Ref:=ReferenceBranchSelection.ReferenceBranchSelection.
Theorem actual_word choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:V.edge_view choices phase previous inputs states)owner issue:
 stores owner=Some issue ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 Store.acc 9773%num(A.lane_store view)=low 32(Store.acc 8378%num issue).
Proof.
 move=>At Slot.
 have[words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have[_[_ Instructions]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _(V.view_root view).
 have Instruction:=Instructions owner Slot. rewrite(Projection owner)At in Instruction.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Instruction.
 change(Store.acc 9773%num(A.lane_store view)=MscratchInstructionFields.MscratchInstructionFields.checker_expression(Store.acc 8378%num issue))in Instruction.
 by rewrite MscratchInstructionFields.MscratchInstructionFields.checker_expression_low P.fit_uint_low(low_low _ (erefl true:32<=64))in Instruction.
Qed.
Theorem actual_pattern choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:V.edge_view choices phase previous inputs states)owner issue n:
 n<6 ->stores owner=Some issue ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 is_zero(Store.acc(Ref.guard n)(A.lane_store view))=false ->B.branch_pattern n(Store.acc 8378%num issue).
Proof.
 move=>Bound At Slot Active.
 have Word:=actual_word choices k states tokens stores History view owner issue At Slot.
 have[Valid[Original Decode]]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction view n Bound Active.
 have Match:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern(Ref.row n)view(Ref.member n Bound)Active.
 rewrite(Ref.mask n Bound)(Ref.literal n Bound)Decode Word !(low_low _ (leqnn 32))in Match.
 exact Match.
Qed.
Print Assumptions actual_pattern.
End BranchRecordedInstruction.
