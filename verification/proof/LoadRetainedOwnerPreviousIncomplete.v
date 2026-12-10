From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import ActualRegisterLane.
From NutProof Require EXMemoryReportExecutionAncestor EXMemoryRequestPipelineTrace EXMemoryReportJointWitness.
Module LoadRetainedOwnerPreviousIncomplete.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module W:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.
Module A:=ActualRegisterLane.ActualRegisterLane.
Definition store {choices}(point:P.point choices):=A.lane_store(P.actual choices point).

Lemma old_next_ex_previous_incomplete k values tokens owner:
 Nat.lt owner k ->T.ex_token(T.advance_tokens k values tokens)=Some owner ->
 is_zero(Store.acc 8256%num values)=true.
Proof.
 move=>Bound. unfold T.advance_tokens. cbn[T.ex_token].
 case:(is_zero(Store.acc 1297%num values));last discriminate.
 case:(is_zero(Store.acc 8381%num values));last discriminate.
 case:(is_zero(Store.acc 8324%num values)).
 - case:(is_zero(Store.acc 8256%num values));[move=>_;reflexivity|discriminate].
 - move=>Equal. injection Equal as Same. subst owner. lia.
Qed.

(* Previous consume clears EX or replaces it by the new edge number;
   neither can retain this strictly older captured owner. *)
Theorem link_same_owner_previous_incomplete q choices initial whole before response captured owner:
 P.link q choices initial whole before response ->
 P.entry choices response=Some captured ->J.capture_token captured=Some owner ->
 T.ex_token(P.tokens choices response)=Some owner ->
 is_zero(Store.acc 8256%num(store before))=true.
Proof.
 move=>Link Entry Token Slot.
 destruct Link as[k older i0 s0 i1 s1 tok origin entry labels cache query output v0 v1 Execution Prefix History].
 cbn[P.point_of P.entry P.tokens P.actual store]in Entry,Slot|-*.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Cache:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Queue:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.projects_same_queue _ _ _ _ _ _ _ _ _ Cache.
 have Joint:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.projects_same_joint _ _ _ _ _ _ _ _ Queue.
 have Witness:=W.same_history_capture_witness _ _ _ _ _ _ Joint captured Entry.
 have TokenBound:=W.witnessed_token_bound _ _ _ _ Witness Token.
 have CaptureBound:=W.capture_earlier _ _ _ _ _ _ Joint captured Entry.
 have First:Nat.lt owner(J.capture_cycle captured)by apply/ltP;exact TokenBound.
 have Second:Nat.lt(J.capture_cycle captured)k.+1 by apply/ltP;exact CaptureBound.
 have Bound:Nat.lt owner k by lia.
 exact(old_next_ex_previous_incomplete k(A.lane_store v0)tok owner Bound Slot).
Qed.
Print Assumptions link_same_owner_previous_incomplete.
End LoadRetainedOwnerPreviousIncomplete.
