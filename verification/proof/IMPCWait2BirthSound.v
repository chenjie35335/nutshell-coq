From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCConcreteCausalLedger IMWait2SequentialResumeCause IBFWait2ResumePCCompatibility IMExtraSixRequestFirstCF IMFetchRequestConsumeAnchor IBFExtraWaitingPCSources.
Module IMPCWait2BirthSound.
Module Debt:=IMPCConcreteCausalLedger.IMPCConcreteCausalLedger.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module F:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
Module Path:=IMWait2RequestAnchorSpan.IMWait2RequestAnchorSpan.
Module W:=IBFWaitingPCRHold.IBFWaitingPCRHold.
Module X:=IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.
Module Fit:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.

Theorem actual_compatible choices initial whole producer first parent records:
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole producer first ->
 Debt.sequential_six(Debt.point_store choices producer) ->
 Path.span choices initial whole first parent ->
 S.execution choices initial whole parent records ->D.domain choices initial whole ->
 F.capturing(Debt.point_store choices parent) ->
 Store.acc 51294%num(Debt.point_store choices parent)=from_nat 2 2 ->
 J.raw_compatibility(J.Wait2Upper(P.cycle choices producer)(Debt.point_store choices producer)(P.cycle choices parent)(Debt.point_store choices parent)) ->
 low 39(Debt.plus4(Debt.point_store choices parent))=
 low 39(cat(from_nat 3 2)(extract 38 3(Store.acc 46566%num(Debt.point_store choices parent)))).
Proof.
 move=>Enter[State[Offset[Ordinary[Input[SeqBit[Reset Flush]]]]]]Span Run Domain Capture Waiting Compatible.
 have Active:is_zero(Store.acc 46570%num(A.lane_store(P.actual choices producer)))=false by rewrite Input.
 have Clear:=IMFetchRequestConsumeAnchor.IMFetchRequestConsumeAnchor.uncanceled(P.actual choices producer)Reset Flush.
 have[_[Mask[_ ResetIBF]]]:=IMExtraSixRequestFirstCF.IMExtraSixRequestFirstCF.hot_controls(P.actual choices producer)Active Clear.
 have[_[_[_[_[ParentMask _]]]]]:=F.actual_capture choices initial whole parent records Run Domain Capture.
 have Saved:=W.from_extra_cursor choices initial whole producer first parent Enter State Offset Ordinary Input Mask ResetIBF
 (IMWait2SequentialResumeCause.IMWait2SequentialResumeCause.saved_span choices initial whole first parent Span)(or_introl Waiting)ParentMask.
 have ProducerPC:=X.extra_pc(P.actual choices producer)State Mask.
 rewrite ProducerPC Offset in Saved.
 have Width:size(cat(from_nat 3 6)(extract 38 3(Store.acc 46566%num(A.lane_store(P.actual choices producer)))) )=39 by rewrite size_cat size_from_nat size_extract.
 rewrite(Fit.fit_at_width 39 _ Width)in Saved.
 unfold Debt.plus4,Debt.point_store. rewrite Saved.
 rewrite(IBFWait2ResumePCCompatibility.IBFWait2ResumePCCompatibility.six_plus_four _ (size_extract 38 3 _)).
 change(extract 38 3(Store.acc 46566%num(A.lane_store(P.actual choices parent)))=succB(extract 38 3(Store.acc 46566%num(A.lane_store(P.actual choices producer)))))in Compatible.
 by rewrite Compatible.
Qed.
Print Assumptions actual_compatible.
End IMPCWait2BirthSound.
