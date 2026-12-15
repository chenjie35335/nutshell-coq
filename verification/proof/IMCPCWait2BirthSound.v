From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCConcreteCausalLedger IMCWait2SavedSpan IBFWait2ResumePCCompatibility IMCPCFetchSourceFields IMCFetchRequestConsumeAnchor IBFExtraWaitingPCSources.
Module IMCPCWait2BirthSound.

Theorem actual_compatible choices initial whole producer first parent records:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole producer first ->
 IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.sequential_six(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices producer) ->
 IMCWait2RequestAnchorSpan.IMCWait2RequestAnchorSpan.span choices initial whole first parent ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole parent records ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent) ->
 Store.acc 51294%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)=from_nat 2 2 ->
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_compatibility(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Wait2Upper(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices producer)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices producer)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)) ->
 low 39(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.plus4(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))=
 low 39(cat(from_nat 3 2)(extract 38 3(Store.acc 46566%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)))).
Proof.
 move=>Enter[State[Offset[Ordinary[Input[SeqBit[Reset Flush]]]]]]Span Run Capture Waiting Compatible.
 have Active:is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer)))=false by rewrite Input.
 have Clear:=IMCFetchRequestConsumeAnchor.IMCFetchRequestConsumeAnchor.uncanceled(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer)Reset Flush.
 have[_[Mask[_ ResetIBF]]]:=IMCPCFetchSourceFields.IMCPCFetchSourceFields.hot_controls(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer)Active Clear.
 have[_[_[_[ParentMask _]]]]:=IMCCaptureControlFacts.IMCCaptureControlFacts.actual_capture choices initial whole parent records Run Capture.
 have Saved:=IBFWaitingPCRHold.IBFWaitingPCRHold.from_extra_cursor choices initial whole producer first parent Enter State Offset Ordinary Input Mask ResetIBF
 (IMCWait2SavedSpan.IMCWait2SavedSpan.saved_span choices initial whole first parent Span)(or_introl Waiting)ParentMask.
 have ProducerPC:=IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.extra_pc(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer)State Mask.
 rewrite ProducerPC Offset in Saved.
 have Width:size(cat(from_nat 3 6)(extract 38 3(Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer)))) )=39 by rewrite size_cat size_from_nat size_extract.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 39 _ Width)in Saved.
 unfold IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.plus4,IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store. rewrite Saved.
 rewrite(IBFWait2ResumePCCompatibility.IBFWait2ResumePCCompatibility.six_plus_four _ (size_extract 38 3 _)).
 change(extract 38 3(Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices parent)))=succB(extract 38 3(Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer)))))in Compatible.
 by rewrite Compatible.
Qed.
End IMCPCWait2BirthSound.
