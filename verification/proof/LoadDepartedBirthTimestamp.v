From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import ActualRegisterLane.
From NutProof Require EXMemoryReportExecutionAncestorFacts EXMemoryReportJointWitness EXMemoryRequestPipelineTrace.
Module LoadDepartedBirthTimestamp.






Definition store {choices}(point:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point).

Lemma advance_old_absent k values tokens owner:
 Nat.lt owner k ->NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens<>Some owner ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k values tokens)<>Some owner /\
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k values tokens)<>Some owner.
Proof.
 move=>Bound Absent. unfold NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens. cbn[NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]. split.
 - case:(is_zero(Store.acc 1297%num values));last discriminate.
   case:(is_zero(Store.acc 8381%num values));last discriminate.
   case:(is_zero(Store.acc 8324%num values)).
   + case:(is_zero(Store.acc 8256%num values));[exact Absent|discriminate].
   + move=>Equal. injection Equal as Same. subst owner. lia.
 - case:(is_zero(Store.acc 1297%num values)&&is_zero(Store.acc 8320%num values)&&~~is_zero(Store.acc 8256%num values));[exact Absent|discriminate].
Qed.

Lemma captured_owner_older_incoming q choices initial whole before response captured owner:
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole before response ->NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response=Some captured ->NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->
 Nat.lt owner(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before).
Proof.
 move=>Link Entry Token.
 destruct Link as[k older i0 s0 i1 s1 tok origin entry labels cache query output v0 v1 Execution Prefix History].
 cbn[NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle]in Entry|-*.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Cache:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Queue:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.projects_same_queue _ _ _ _ _ _ _ _ _ Cache.
 have Joint:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.projects_same_joint _ _ _ _ _ _ _ _ Queue.
 have Witness:=NutProof.EXMemoryReportJointWitness.EXMemoryReportJointWitness.same_history_capture_witness _ _ _ _ _ _ Joint captured Entry.
 have TokenBound:=NutProof.EXMemoryReportJointWitness.EXMemoryReportJointWitness.witnessed_token_bound _ _ _ _ Witness Token.
 have CaptureBound:=NutProof.EXMemoryReportJointWitness.EXMemoryReportJointWitness.capture_earlier _ _ _ _ _ _ Joint captured Entry.
 have First:Nat.lt owner(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle captured)by apply/ltP;exact TokenBound.
 have Second:Nat.lt(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle captured)k.+1 by apply/ltP;exact CaptureBound.
 lia.
Qed.
Lemma link_old_absent q choices initial whole before after owner:
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole before after ->Nat.lt owner(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before) ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)<>Some owner ->
 Nat.lt owner(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after) /\NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)<>Some owner /\NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)<>Some owner.
Proof.
 move=>Link Bound Absent.
 destruct Link as[k older i0 s0 i1 s1 tok origin captured queued credit pending buffered v0 v1 Execution Prefix History].
 cbn[NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens]in Bound,Absent|-*.
 split;first lia. exact(advance_old_absent k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)tok owner Bound Absent).
Qed.
Lemma ancestor_old_absent q choices initial whole n first last owner:
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial whole n first last ->Nat.lt owner(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices first) ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices first)<>Some owner ->NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices first)<>Some owner ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices last)<>Some owner /\NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices last)<>Some owner.
Proof.
 move=>Path. induction Path as[first|n first middle last Link Path IH].
 - move=>Bound EX WB. exact(conj EX WB).
 - move=>Bound EX WB. have[NextBound[NextEX NextWB]]:=link_old_absent _ _ _ _ _ _ _ Link Bound EX.
   exact(IH NextBound NextEX NextWB).
Qed.
Lemma positive_ancestor_old_ex_absent q choices initial whole n first last owner:
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial whole n.+1 first last ->Nat.lt owner(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices first) ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices first)<>Some owner ->NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices last)<>Some owner.
Proof.
 move=>Path Bound EX. inversion Path as[|steps start middle finish Link Tail];subst.
 have[NextBound[NextEX NextWB]]:=link_old_absent _ _ _ _ _ _ _ Link Bound EX.
 exact(proj2(ancestor_old_absent _ _ _ _ _ _ _ _ Tail NextBound NextEX NextWB)).
Qed.

(* No later issue edge can reuse an old retained capture identity. Thus a
   departed accepted response and its same-owner WB are this very point,
   rather than two independently equal-valued states. *)
Theorem departed_birth_is_current q choices initial whole before response current steps captured owner:
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole before response ->NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response=Some captured ->NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial whole steps response current ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)<>Some owner ->NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->
 steps=0 /\response=current.
Proof.
 move=>Link Entry Token Path Departed WB.
 have Age:=captured_owner_older_incoming q choices initial whole before response captured owner Link Entry Token.
 have Cycle:=NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle q choices initial whole before response Link.
 have ResponseAge:Nat.lt owner(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response)by lia.
 have Zero:steps=0.
 { destruct steps as[|steps];first reflexivity.
   exfalso. exact(positive_ancestor_old_ex_absent q choices initial whole steps response current owner Path ResponseAge Departed WB). }
 split;first exact Zero. subst steps. inversion Path;subst;reflexivity.
Qed.
Print Assumptions departed_birth_is_current.
End LoadDepartedBirthTimestamp.
