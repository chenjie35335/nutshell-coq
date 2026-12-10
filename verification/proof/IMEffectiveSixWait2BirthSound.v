From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCConcreteCausalLedger IBFEffectiveSixActualCarry IBFEffectiveSixPCSource IBFWait2ResumePCCompatibility.
Module IMEffectiveSixWait2BirthSound.
Module Debt:=IMPCConcreteCausalLedger.IMPCConcreteCausalLedger.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module F:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
Module W:=IBFWaitingPCRHold.IBFWaitingPCRHold.
Module Fit:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Theorem saved_emission choices initial whole producer first parent extra:
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole producer first ->
 Store.acc 51294%num(Debt.point_store choices producer)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(Debt.point_store choices producer)=from_nat 3 6 ->
 Store.acc 51324%num(Debt.point_store choices producer)=[::false] ->
 Store.acc 46570%num(Debt.point_store choices producer)=[::true] ->
 Store.acc 46488%num(Debt.point_store choices producer)=[::false] ->
 is_zero(Store.acc 46571%num(Debt.point_store choices producer))=true ->
 W.span choices initial whole first parent ->W.waiting(Debt.point_store choices parent) ->
 Store.acc 46488%num(Debt.point_store choices parent)=[::false] ->
 Store.acc 51299%num(Debt.point_store choices parent)=cat(from_nat 3 6)(extract 38 3(Store.acc 46566%num(Debt.point_store choices producer))).
Proof.
 move=>Link State Offset Ordinary Input Mask Reset Span Waiting ParentMask.
 have[_[Saved _]]:=IBFEffectiveSixActualCarry.IBFEffectiveSixActualCarry.actual_step choices initial whole producer first extra Link State Offset Ordinary Input Mask Reset.
 have PC:=IBFEffectiveSixPCSource.IBFEffectiveSixPCSource.actual_pc(P.actual choices producer)extra State Offset Mask.
 rewrite(W.emission choices initial whole first parent Span Waiting ParentMask)Saved Fit.fit_idempotent PC.
 apply Fit.fit_at_width. by rewrite size_cat size_from_nat size_extract.
Qed.
Theorem actual_compatible choices initial whole producer first parent records extra:
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole producer first ->
 Store.acc 51294%num(Debt.point_store choices producer)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(Debt.point_store choices producer)=from_nat 3 6 ->
 Store.acc 51324%num(Debt.point_store choices producer)=[::false] ->
 Store.acc 46570%num(Debt.point_store choices producer)=[::true] ->
 Store.acc 46488%num(Debt.point_store choices producer)=[::false] ->
 is_zero(Store.acc 46571%num(Debt.point_store choices producer))=true ->
 W.span choices initial whole first parent ->S.execution choices initial whole parent records ->D.domain choices initial whole ->
 F.capturing(Debt.point_store choices parent) ->Store.acc 51294%num(Debt.point_store choices parent)=from_nat 2 2 ->
 J.raw_compatibility(J.Wait2Upper(P.cycle choices producer)(Debt.point_store choices producer)(P.cycle choices parent)(Debt.point_store choices parent)) ->
 low 39(Debt.plus4(Debt.point_store choices parent))=
 low 39(cat(from_nat 3 2)(extract 38 3(Store.acc 46566%num(Debt.point_store choices parent)))).
Proof.
 move=>Link State Offset Ordinary Input Mask Reset Span Run Domain Capture Waiting Compatible.
 have[_[_[_[_[ParentMask _]]]]]:=F.actual_capture choices initial whole parent records Run Domain Capture.
 have Saved:=saved_emission choices initial whole producer first parent extra Link State Offset Ordinary Input Mask Reset Span(or_introl Waiting)ParentMask.
 unfold Debt.plus4. rewrite Saved(IBFWait2ResumePCCompatibility.IBFWait2ResumePCCompatibility.six_plus_four _ (size_extract 38 3 _)).
 change(extract 38 3(Store.acc 46566%num(Debt.point_store choices parent))=succB(extract 38 3(Store.acc 46566%num(Debt.point_store choices producer))))in Compatible.
 by rewrite Compatible.
Qed.
Print Assumptions saved_emission.
Print Assumptions actual_compatible.
End IMEffectiveSixWait2BirthSound.
