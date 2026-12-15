From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require RecordedIssueImmediateFunction CheckerIssueDecodedOperands DUTBitwiseImmediateI ReferenceSLLWGuardExclusion DUTDecodedInstructionSources DUTRawRegisterSource DUTRawSourceKinds DUTIssueSelectedOperands.
From NutProof Require DUTBranchSelectedOperands ReferenceBranchSelection ReferenceBranchInstructionFields ReferenceBranchSourceIndices.
From NutProof Require DUTBranchCaptureFunction.
Module BranchRecordedFunction.








Theorem actual_recorded_function choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)owner issue n:
 n<6 ->stores owner=Some issue ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 is_zero(Store.acc(ReferenceBranchSelection.ReferenceBranchSelection.guard n)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue)=from_nat 3 0 ->
 Store.acc 8336%num issue=from_nat 7(DUTBranchResolvedTarget.DUTBranchResolvedTarget.function_code n).
Proof.
 move=>Bound At Slot Active IssueUnit.
 have[enqueue[source[Earlier[Capture[Payload[InputFunction[InputFU Fields]]]]]]]:=RecordedIssueImmediateFunction.RecordedIssueImmediateFunction.recorded_packet_payload_function_fu choices k states tokens stores History owner issue At.
 have Word:=Fields 0 Logic.eq_refl. have Index:=Fields 1 Logic.eq_refl. have Index2:=Fields 2 Logic.eq_refl.
 have Kind:=Fields 3 Logic.eq_refl. have RightKind:=Fields 4 Logic.eq_refl.
 change(Store.acc 8378%num issue=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num source))in Word.
 change(Store.acc 8099%num issue=LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc 3345%num source))in Index.
 change(Store.acc 8098%num issue=LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc 3344%num source))in Index2.
 change(Store.acc 8103%num issue=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3349%num source))in Kind.
 change(Store.acc 8102%num issue=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3348%num source))in RightKind.
 have[words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have[_[_ Instructions]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Instruction:=Instructions owner Slot. rewrite(Projection owner)At in Instruction.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Instruction.
 rewrite Word CheckerIssueDecodedOperands.CheckerIssueDecodedOperands.checker_fit in Instruction.
 change(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false source)in Instruction.
 destruct Capture as[o[i[s[origins[capture[Prefix[Same Captured]]]]]]]. subst source.
 have[Valid[Accept Decode]]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction view n Bound Active.
 have Match:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern(ReferenceBranchSelection.ReferenceBranchSelection.row n)view(ReferenceBranchSelection.ReferenceBranchSelection.member n Bound)Active.
 rewrite(ReferenceBranchSelection.ReferenceBranchSelection.mask n Bound)(ReferenceBranchSelection.ReferenceBranchSelection.literal n Bound)in Match.
 rewrite Decode Instruction(DUTBitwiseImmediateI.DUTBitwiseImmediateI.source_word_low capture)(low_low _ (leqnn 32))in Match.
 have Pattern:BranchInstruction.BranchInstruction.branch_pattern n(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store capture))by exact Match.
 have Unit:LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store capture))=from_nat 3 0.
 { move:IssueUnit. by rewrite InputFU ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. }
 have Function:=DUTBranchCaptureFunction.DUTBranchCaptureFunction.fitted_normal capture n Bound Pattern Unit.
 by rewrite InputFunction Function.
Qed.
Print Assumptions actual_recorded_function.
End BranchRecordedFunction.
