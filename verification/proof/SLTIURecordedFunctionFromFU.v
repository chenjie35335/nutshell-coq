From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ADDRecordedWritebackFields SLTIURecordedWritebackFields SLTIUCaptureFunctionFields.
Module SLTIURecordedFunctionFromFU.


Theorem recorded_function_from_fu choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)owner issue_store:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->stores owner=Some issue_store ->
 is_zero(Store.acc 34500%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue_store)=from_nat 3 0 ->
 Store.acc 8336%num issue_store=from_nat 7 3.
Proof.
 move=>Slot At Active InputFU.
 have[enqueue[source[Earlier[Capture[Word[RD[WEN[Function FU]]]]]]]]:=ADDRecordedWritebackFields.ADDRecordedWritebackFields.recorded_fields choices k states tokens stores History owner issue_store At.
 have[words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have[_[_ Instructions]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Instruction:=Instructions owner Slot. rewrite(Projection owner)At in Instruction.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Instruction.
 rewrite Word CheckerIssueDecodedOperands.CheckerIssueDecodedOperands.checker_fit in Instruction.
 destruct Capture as[o[i[s[origins[source_view[Prefix[Same Captured]]]]]]]. subst source.
 change(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store source_view))in Instruction.
 have[Checker[Accept Decode]]:=ReferenceSLTIUSourceIndices.ReferenceSLTIUSourceIndices.active_instruction view Active.
 have Match:=ReferenceSLTIUGuardExclusion.ReferenceSLTIUGuardExclusion.selected_pattern ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_34500 view ReferenceSLTIUGuardExclusion.ReferenceSLTIUGuardExclusion.selected_member Active.
 change(andB(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(low 32 SLTIUInstructionClassDecode.SLTIUInstructionClassDecode.mask)=ReferenceSLTIUGuardExclusion.ReferenceSLTIUGuardExclusion.literal32 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_34500)in Match.
 rewrite Decode Instruction(DUTBitwiseImmediateI.DUTBitwiseImmediateI.source_word_low source_view)(low_low _ (leqnn 32))in Match.
 have RawPattern:=SLTIURecordedWritebackFields.SLTIURecordedWritebackFields.from_low32 _ Match.
 have Pattern:SLTIUInstructionClassDecode.SLTIUInstructionClassDecode.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view)).
 { rewrite(DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 source_view). exact(proj2(SLTIUSelectedSourceFields.SLTIUSelectedSourceFields.pattern_fit _)RawPattern). }
 rewrite FU !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in InputFU.
 have[Clear ActualFunction]:=SLTIUCaptureFunctionFields.SLTIUCaptureFunctionFields.fitted_input_fu_zero_function source_view Pattern InputFU.
 by rewrite Function ActualFunction.
Qed.
Print Assumptions recorded_function_from_fu.
End SLTIURecordedFunctionFromFU.
