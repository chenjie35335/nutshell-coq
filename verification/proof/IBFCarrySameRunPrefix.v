From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require IBFCarryPCOwnerHistory IBFCarryRequestJointExecution LoadSynchronizedReceiptExecution EXMemoryReportExecutionAncestor EXMemoryReportExecutionAncestorFacts.
Module IBFCarrySameRunPrefix.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module O:=IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.
Definition supported choices initial whole(current:P.point choices)(carry:O.origin):Prop:=
 forall id source,carry=Some(id,source) ->
 exists capture prior_records distance,
 S.execution choices initial whole capture prior_records /\P.cycle choices capture=id /\
 P.ancestor Q.LoadQueue choices initial whole distance capture current /\
 A.lane_store(P.actual choices capture)=source /\O.overwrite source=true.
Lemma link_history choices initial whole before after carry:
 P.link Q.LoadQueue choices initial whole before after ->
 O.history choices(P.cycle choices before)(P.previous choices before)carry ->
 O.history choices(P.cycle choices after)(P.previous choices after)
 (O.advance(P.cycle choices before)(A.lane_store(P.actual choices before))carry).
Proof.
 move=>Link Old. destruct Link as[k older i0 s0 i1 s1 tok stores entry labels cache query output v0 v1 Actual Prefix Trace].
 cbn[P.cycle P.previous P.actual P.point_of]in Old|-*.
 exact(O.step choices k older i0 s0 carry v0 Old).
Qed.
Lemma advance_supported choices initial whole before after records carry:
 S.execution choices initial whole before records ->P.link Q.LoadQueue choices initial whole before after ->
 supported choices initial whole before carry ->
 supported choices initial whole after(O.advance(P.cycle choices before)(A.lane_store(P.actual choices before))carry).
Proof.
 move=>Execution Link Old id source At.
 unfold O.advance in At. case Enabled:(O.overwrite(A.lane_store(P.actual choices before)))in At.
 - inversion At;subst id source. exists before,records,1.
   split;first exact Execution. split;first reflexivity.
   split;first exact(P.earlier Q.LoadQueue choices initial whole 0 before after after Link(P.here Q.LoadQueue choices initial whole after)).
   exact(conj Logic.eq_refl Enabled).
 - have[capture[prior_records[distance[Past[Cycle[Path[Same Overwrite]]]]]]]:=Old id source At.
   exists capture,prior_records,(Nat.add distance 1). split;first exact Past. split;first exact Cycle.
   split;last exact(conj Same Overwrite).
   apply(P.compose Q.LoadQueue choices initial whole distance 1 capture before after Path).
   exact(P.earlier Q.LoadQueue choices initial whole 0 before after after Link(P.here Q.LoadQueue choices initial whole after)).
Qed.
(* The saved carry may be overwritten with output invalid and is held across
   redirects. This replay records the exact earlier actual S point rather
   than choosing another history whose cycle happens to match. *)
Theorem actual_prefix choices initial whole current records:
 S.execution choices initial whole current records ->
 exists carry,O.history choices(P.cycle choices current)(P.previous choices current)carry /\
 supported choices initial whole current carry.
Proof.
 move=>Execution. induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace|before after records Past IH Link Eval].
 - exists None. split;first exact(O.initialized choices reset_inputs initial Init).
   move=>id source At;discriminate At.
 - have[carry[History Sources]]:=IH.
   exists(O.advance(P.cycle choices before)(A.lane_store(P.actual choices before))carry).
   exact(conj(link_history _ _ _ _ _ _ Link History)(advance_supported _ _ _ _ _ _ _ Past Link Sources)).
Qed.
Theorem actual_waiting_source choices initial whole current records:
 S.execution choices initial whole current records ->
 (Store.acc 51294%num(A.lane_store(P.actual choices current))=from_nat 2 2 \/
 Store.acc 51294%num(A.lane_store(P.actual choices current))=from_nat 2 3) ->
 Store.acc 46488%num(A.lane_store(P.actual choices current))=[::false] ->
 exists carry,O.history choices(P.cycle choices current)(P.previous choices current)carry /\
 Store.acc 51299%num(A.lane_store(P.actual choices current))=O.value carry /\
 supported choices initial whole current carry.
Proof.
 move=>Execution State Mask. have[carry[History Sources]]:=actual_prefix choices initial whole current records Execution.
 exists carry. split;first exact History.
 exact(conj(IBFCarryRequestJointExecution.IBFCarryRequestJointExecution.waiting_value choices(P.cycle choices current)(P.previous choices current)(P.inputs choices current)(P.states choices current)carry(P.actual choices current)History State Mask)Sources).
Qed.
Print Assumptions actual_waiting_source.
End IBFCarrySameRunPrefix.
