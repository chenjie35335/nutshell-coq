From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require IBFWaitingPCRHold IBFExtraWaitingPCSources.
Module IBFWait2ResumePCCompatibility.






Lemma upper_increment upper:
 (full_adder_zip true(extzip0 upper[::])).2=succB upper.
Proof.
 rewrite /extzip0 extzip_zip /= ?subn0 ?sub0n ?cats0 full_adder_zip_B1 unzip1_zip;[reflexivity|by rewrite size_zeros].
Qed.
Lemma raw_six_plus_four upper:
 LoFirrtl.addB_ext(cat(from_nat 3 6)upper)(from_nat 3 4)=
 let result:=full_adder_zip true(extzip0 upper[::])in rcons(cat(from_nat 3 2)result.2)result.1.
Proof.
 change(LoFirrtl.addB_ext([::false;true;true]++upper)[::false;false;true]=
 let result:=full_adder_zip true(extzip0 upper[::])in rcons([::false;true;false]++result.2)result.1).
 unfold LoFirrtl.addB_ext,LoFirrtl.adcB_ext,LoFirrtl.full_adder_ext.
 cbn[from_nat joinlsb cat extzip0 extzip full_adder_zip bool_adder].
 case:(full_adder_zip true(extzip0 upper[::]))=>carry bits. reflexivity.
Qed.
Lemma six_plus_four upper:size upper= 36 ->
 low 39(LoFirrtl.addB_ext(cat(from_nat 3 6)upper)(from_nat 3 4))=cat(from_nat 3 2)(succB upper).
Proof.
 move=>Width. rewrite raw_six_plus_four.
 case Pair:(full_adder_zip true(extzip0 upper[::]))=>[carry bits].
 have Increment:=upper_increment upper. rewrite Pair /= in Increment. subst bits.
 change(low 39(rcons(cat(from_nat 3 2)(succB upper))carry)=cat(from_nat 3 2)(succB upper)).
 rewrite -cats1. apply low_size_cat. by rewrite size_cat size_from_nat size_succB Width.
Qed.
Lemma raw_compatible_iff old_upper new_upper:size old_upper= 36 ->
 cat(from_nat 3 2)new_upper=
 low 39(LoFirrtl.addB_ext(cat(from_nat 3 6)old_upper)(from_nat 3 4)) <->new_upper=succB old_upper.
Proof.
 move=>Width. rewrite(six_plus_four old_upper Width). split.
 - move=>Equal. by apply List.app_inv_head in Equal.
 - move=>Equal. by rewrite Equal.
Qed.
(* This is a primitive incoming-packet condition as an iff conclusion.
   Holding an old packet or redirecting to another packet is not assumed
   compatible with the sequential successor. *)
Theorem actual_resume_iff choices initial whole cursor first waiting resume:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole cursor first ->
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices cursor))=from_nat 2 1 ->
 Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices cursor))=from_nat 3 6 ->
 Store.acc 51324%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices cursor))=[::false] ->
 Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices cursor))=[::true] ->
 Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices cursor))=[::false] ->
 is_zero(Store.acc 46571%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices cursor)))=true ->
 IBFWaitingPCRHold.IBFWaitingPCRHold.span choices initial whole first waiting ->IBFWaitingPCRHold.IBFWaitingPCRHold.waiting(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices waiting)) ->
 Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices waiting))=[::false] ->
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices resume))=from_nat 2 1 ->
 Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices resume))=from_nat 3 2 ->
 Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices resume))=[::false] ->
 (Store.acc 51299%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices resume))=
 low 39(LoFirrtl.addB_ext(Store.acc 51299%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices waiting)))(from_nat 3 4)) <->
 extract 38 3(Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices resume)))=
 succB(extract 38 3(Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices cursor))))).
Proof.
 move=>Link State Offset Ordinary Input Mask Reset Path Waiting WaitingMask ResumeState ResumeOffset ResumeMask.
 have Emission:=IBFWaitingPCRHold.IBFWaitingPCRHold.from_extra_cursor choices initial whole cursor first waiting Link State Offset Ordinary Input Mask Reset Path Waiting WaitingMask.
 have CursorPC:=IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.extra_pc(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices cursor)State Mask.
 have ResumePC:=IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.extra_pc(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices resume)ResumeState ResumeMask.
 rewrite Emission CursorPC ResumePC Offset ResumeOffset.
 have Width:size(cat(from_nat 3 6)(extract 38 3(Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices cursor)))))= 39 by rewrite size_cat size_from_nat size_extract.
 have Fitted:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 39(cat(from_nat 3 6)(extract 38 3(Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices cursor)))))Width.
 rewrite Fitted. apply raw_compatible_iff. exact(size_extract 38 3 _).
Qed.
Print Assumptions actual_resume_iff.
End IBFWait2ResumePCCompatibility.
