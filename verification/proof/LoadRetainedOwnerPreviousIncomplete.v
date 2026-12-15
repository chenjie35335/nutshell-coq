From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import ActualRegisterLane.
From NutProof Require EXMemoryReportExecutionAncestor EXMemoryRequestPipelineTrace EXMemoryReportJointWitness.
Module LoadRetainedOwnerPreviousIncomplete.





Definition store {choices}(point:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point).

Lemma old_next_ex_previous_incomplete k values tokens owner:
 Nat.lt owner k ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k values tokens)=Some owner ->
 is_zero(Store.acc 8256%num values)=true.
Proof.
 move=>Bound. unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens. cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token].
 case:(is_zero(Store.acc 1297%num values));last discriminate.
 case:(is_zero(Store.acc 8381%num values));last discriminate.
 case:(is_zero(Store.acc 8324%num values)).
 - case:(is_zero(Store.acc 8256%num values));[move=>_;reflexivity|discriminate].
 - move=>Equal. injection Equal as Same. subst owner. lia.
Qed.

(* Previous consume clears EX or replaces it by the new edge number;
   neither can retain this strictly older captured owner. *)
Theorem link_same_owner_previous_incomplete q choices initial whole before response captured owner:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole before response ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response=Some captured ->EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)=Some owner ->
 is_zero(Store.acc 8256%num(store before))=true.
Proof.
 move=>Link Entry Token Slot.
 destruct Link as[k older i0 s0 i1 s1 tok origin entry labels cache query output v0 v1 Execution Prefix History].
 cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual store]in Entry,Slot|-*.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Cache:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Queue:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.projects_same_queue _ _ _ _ _ _ _ _ _ Cache.
 have Joint:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.projects_same_joint _ _ _ _ _ _ _ _ Queue.
 have Witness:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.same_history_capture_witness _ _ _ _ _ _ Joint captured Entry.
 have TokenBound:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.witnessed_token_bound _ _ _ _ Witness Token.
 have CaptureBound:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.capture_earlier _ _ _ _ _ _ Joint captured Entry.
 have First:Nat.lt owner(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle captured)by apply/ltP;exact TokenBound.
 have Second:Nat.lt(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle captured)k.+1 by apply/ltP;exact CaptureBound.
 have Bound:Nat.lt owner k by lia.
 exact(old_next_ex_previous_incomplete k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tok owner Bound Slot).
Qed.
Print Assumptions link_same_owner_previous_incomplete.
End LoadRetainedOwnerPreviousIncomplete.
