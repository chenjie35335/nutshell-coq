From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCConcreteCausalLedger IBFEffectiveSixActualCarry IBFEffectiveSixPCSource IBFWait2ResumePCCompatibility.
Module IMCEffectiveSixWait2BirthSound.
Theorem saved_emission choices initial whole producer first parent extra:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole producer first ->
 Store.acc 51294%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices producer)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices producer)=from_nat 3 6 ->
 Store.acc 51324%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices producer)=[::false] ->
 Store.acc 46570%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices producer)=[::true] ->
 Store.acc 46488%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices producer)=[::false] ->
 is_zero(Store.acc 46571%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices producer))=true ->
 IBFWaitingPCRHold.IBFWaitingPCRHold.span choices initial whole first parent ->IBFWaitingPCRHold.IBFWaitingPCRHold.waiting(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent) ->
 Store.acc 46488%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)=[::false] ->
 Store.acc 51299%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)=cat(from_nat 3 6)(extract 38 3(Store.acc 46566%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices producer))).
Proof.
 move=>Link State Offset Ordinary Input Mask Reset Span Waiting ParentMask.
 have[_[Saved _]]:=IBFEffectiveSixActualCarry.IBFEffectiveSixActualCarry.actual_step choices initial whole producer first extra Link State Offset Ordinary Input Mask Reset.
 have PC:=IBFEffectiveSixPCSource.IBFEffectiveSixPCSource.actual_pc(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices producer)extra State Offset Mask.
 rewrite(IBFWaitingPCRHold.IBFWaitingPCRHold.emission choices initial whole first parent Span Waiting ParentMask)Saved ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent PC.
 apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_cat size_from_nat size_extract.
Qed.
Theorem actual_compatible choices initial whole producer first parent records extra:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole producer first ->
 Store.acc 51294%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices producer)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices producer)=from_nat 3 6 ->
 Store.acc 51324%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices producer)=[::false] ->
 Store.acc 46570%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices producer)=[::true] ->
 Store.acc 46488%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices producer)=[::false] ->
 is_zero(Store.acc 46571%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices producer))=true ->
 IBFWaitingPCRHold.IBFWaitingPCRHold.span choices initial whole first parent ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole parent records ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent) ->Store.acc 51294%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)=from_nat 2 2 ->
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_compatibility(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Wait2Upper(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices producer)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices producer)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)) ->
 low 39(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.plus4(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))=
 low 39(cat(from_nat 3 2)(extract 38 3(Store.acc 46566%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)))).
Proof.
 move=>Link State Offset Ordinary Input Mask Reset Span Run Capture Waiting Compatible.
 have[_[_[_[ParentMask _]]]]:=IMCCaptureControlFacts.IMCCaptureControlFacts.actual_capture choices initial whole parent records Run Capture.
 have Saved:=saved_emission choices initial whole producer first parent extra Link State Offset Ordinary Input Mask Reset Span(or_introl Waiting)ParentMask.
 unfold IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.plus4. rewrite Saved(IBFWait2ResumePCCompatibility.IBFWait2ResumePCCompatibility.six_plus_four _ (size_extract 38 3 _)).
 change(extract 38 3(Store.acc 46566%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))=succB(extract 38 3(Store.acc 46566%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices producer))))in Compatible.
 by rewrite Compatible.
Qed.
End IMCEffectiveSixWait2BirthSound.
