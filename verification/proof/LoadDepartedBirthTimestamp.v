From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import ActualRegisterLane.
From NutProof Require EXMemoryReportExecutionAncestorFacts EXMemoryReportJointWitness EXMemoryRequestPipelineTrace.
Module LoadDepartedBirthTimestamp.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module W:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.
Module A:=ActualRegisterLane.ActualRegisterLane.
Definition store {choices}(point:P.point choices):=A.lane_store(P.actual choices point).

Lemma advance_old_absent k values tokens owner:
 Nat.lt owner k ->T.ex_token tokens<>Some owner ->
 T.ex_token(T.advance_tokens k values tokens)<>Some owner /\
 T.wb_token(T.advance_tokens k values tokens)<>Some owner.
Proof.
 move=>Bound Absent. unfold T.advance_tokens. cbn[T.ex_token T.wb_token]. split.
 - case:(is_zero(Store.acc 1297%num values));last discriminate.
   case:(is_zero(Store.acc 8381%num values));last discriminate.
   case:(is_zero(Store.acc 8324%num values)).
   + case:(is_zero(Store.acc 8256%num values));[exact Absent|discriminate].
   + move=>Equal. injection Equal as Same. subst owner. lia.
 - case:(is_zero(Store.acc 1297%num values)&&is_zero(Store.acc 8320%num values)&&~~is_zero(Store.acc 8256%num values));[exact Absent|discriminate].
Qed.

Lemma captured_owner_older_incoming q choices initial whole before response captured owner:
 P.link q choices initial whole before response ->P.entry choices response=Some captured ->J.capture_token captured=Some owner ->
 Nat.lt owner(P.cycle choices before).
Proof.
 move=>Link Entry Token.
 destruct Link as[k older i0 s0 i1 s1 tok origin entry labels cache query output v0 v1 Execution Prefix History].
 cbn[P.point_of P.entry P.cycle]in Entry|-*.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Cache:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Queue:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.projects_same_queue _ _ _ _ _ _ _ _ _ Cache.
 have Joint:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.projects_same_joint _ _ _ _ _ _ _ _ Queue.
 have Witness:=W.same_history_capture_witness _ _ _ _ _ _ Joint captured Entry.
 have TokenBound:=W.witnessed_token_bound _ _ _ _ Witness Token.
 have CaptureBound:=W.capture_earlier _ _ _ _ _ _ Joint captured Entry.
 have First:Nat.lt owner(J.capture_cycle captured)by apply/ltP;exact TokenBound.
 have Second:Nat.lt(J.capture_cycle captured)k.+1 by apply/ltP;exact CaptureBound.
 lia.
Qed.
Lemma link_old_absent q choices initial whole before after owner:
 P.link q choices initial whole before after ->Nat.lt owner(P.cycle choices before) ->
 T.ex_token(P.tokens choices before)<>Some owner ->
 Nat.lt owner(P.cycle choices after) /\T.ex_token(P.tokens choices after)<>Some owner /\T.wb_token(P.tokens choices after)<>Some owner.
Proof.
 move=>Link Bound Absent.
 destruct Link as[k older i0 s0 i1 s1 tok origin captured queued credit pending buffered v0 v1 Execution Prefix History].
 cbn[P.point_of P.cycle P.tokens]in Bound,Absent|-*.
 split;first lia. exact(advance_old_absent k(A.lane_store v0)tok owner Bound Absent).
Qed.
Lemma ancestor_old_absent q choices initial whole n first last owner:
 P.ancestor q choices initial whole n first last ->Nat.lt owner(P.cycle choices first) ->
 T.ex_token(P.tokens choices first)<>Some owner ->T.wb_token(P.tokens choices first)<>Some owner ->
 T.ex_token(P.tokens choices last)<>Some owner /\T.wb_token(P.tokens choices last)<>Some owner.
Proof.
 move=>Path. induction Path as[first|n first middle last Link Path IH].
 - move=>Bound EX WB. exact(conj EX WB).
 - move=>Bound EX WB. have[NextBound[NextEX NextWB]]:=link_old_absent _ _ _ _ _ _ _ Link Bound EX.
   exact(IH NextBound NextEX NextWB).
Qed.
Lemma positive_ancestor_old_ex_absent q choices initial whole n first last owner:
 P.ancestor q choices initial whole n.+1 first last ->Nat.lt owner(P.cycle choices first) ->
 T.ex_token(P.tokens choices first)<>Some owner ->T.wb_token(P.tokens choices last)<>Some owner.
Proof.
 move=>Path Bound EX. inversion Path as[|steps start middle finish Link Tail];subst.
 have[NextBound[NextEX NextWB]]:=link_old_absent _ _ _ _ _ _ _ Link Bound EX.
 exact(proj2(ancestor_old_absent _ _ _ _ _ _ _ _ Tail NextBound NextEX NextWB)).
Qed.

(* No later issue edge can reuse an old retained capture identity. Thus a
   departed accepted response and its same-owner WB are this very point,
   rather than two independently equal-valued states. *)
Theorem departed_birth_is_current q choices initial whole before response current steps captured owner:
 P.link q choices initial whole before response ->P.entry choices response=Some captured ->J.capture_token captured=Some owner ->
 P.ancestor q choices initial whole steps response current ->
 T.ex_token(P.tokens choices response)<>Some owner ->T.wb_token(P.tokens choices current)=Some owner ->
 steps=0 /\response=current.
Proof.
 move=>Link Entry Token Path Departed WB.
 have Age:=captured_owner_older_incoming q choices initial whole before response captured owner Link Entry Token.
 have Cycle:=PF.link_cycle q choices initial whole before response Link.
 have ResponseAge:Nat.lt owner(P.cycle choices response)by lia.
 have Zero:steps=0.
 { destruct steps as[|steps];first reflexivity.
   exfalso. exact(positive_ancestor_old_ex_absent q choices initial whole steps response current owner Path ResponseAge Departed WB). }
 split;first exact Zero. subst steps. inversion Path;subst;reflexivity.
Qed.
Print Assumptions departed_birth_is_current.
End LoadDepartedBirthTimestamp.
