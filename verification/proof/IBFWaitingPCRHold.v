From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require IBFExtraWaitingPCSources IBFCarryPCWaitingEmission IBFCarryPCOwnerHistory IBFCarrySameRunPrefix IBFExtraSixActualCarry.
Module IBFWaitingPCRHold.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module E:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module O:=IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.
Module X:=IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.
Module W:=IBFCarryPCWaitingEmission.IBFCarryPCWaitingEmission.
Module B:=IBFCarryPCBindings.IBFCarryPCBindings.
Module Fit:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition waiting store:Prop:=Store.acc 51294%num store=from_nat 2 2 \/Store.acc 51294%num store=from_nat 2 3.
Lemma no_overwrite{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 waiting(A.lane_store view) ->O.overwrite(A.lane_store view)=false.
Proof.
 move=>[State|State].
 - have G0:=X.compare_state view 51345%num 0 2(76,101)(erefl _)(erefl true)State.
   have G1:=X.compare_state view 51363%num 1 2(76,123)(erefl _)(erefl true)State.
   by rewrite /O.overwrite G0 G1 /= andbF.
 - have G0:=X.compare_state view 51345%num 0 3(76,101)(erefl _)(erefl true)State.
   have G1:=X.compare_state view 51363%num 1 3(76,123)(erefl _)(erefl true)State.
   by rewrite /O.overwrite G0 G1 /= andbF.
Qed.
Lemma current_fitted choices initial whole current records:
 S.execution choices initial whole current records ->
 C.fit(Fuint 39)(Store.acc 51288%num(A.lane_store(E.actual choices current)))=
 Store.acc 51288%num(A.lane_store(E.actual choices current)).
Proof.
 move=>Execution.
 have[source[History Support]]:=IBFCarrySameRunPrefix.IBFCarrySameRunPrefix.actual_prefix choices initial whole current records Execution.
 rewrite(O.current_value choices(E.cycle choices current)(E.previous choices current)(E.inputs choices current)(E.states choices current)source(E.actual choices current)History).
 exact(O.fitted source).
Qed.
Theorem actual_link choices initial whole before after records:
 S.execution choices initial whole before records ->E.link Q.LoadQueue choices initial whole before after ->
 waiting(A.lane_store(E.actual choices before)) ->
 Store.acc 51288%num(A.lane_store(E.actual choices after))=Store.acc 51288%num(A.lane_store(E.actual choices before)).
Proof.
 move=>Execution Link Waiting.
 have Fitted:=current_fitted choices initial whole before records Execution.
 have Hold:=O.actual_next(E.actual choices before).
 rewrite(no_overwrite(E.actual choices before)Waiting)in Hold.
 destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace].
 rewrite(A.lane_current_carry v1 51288%num 39 46572%num B.pc_decl_prefix B.pc_decl_suffix(V.view_state v0)(V.view_root v0)B.pc_decl_split B.pc_decl_after B.pc_pending_frame)Hold.
 exact Fitted.
Qed.
(* Every intermediate edge is a real link in the same initialized whole
   execution. Reset or a state change may stop the span; none is ruled out. *)
Inductive span choices initial whole(start:E.point choices):E.point choices->Prop:=
| here:span choices initial whole start start
| step:forall before after records,
 span choices initial whole start before ->S.execution choices initial whole before records ->
 E.link Q.LoadQueue choices initial whole before after ->waiting(A.lane_store(E.actual choices before)) ->
 span choices initial whole start after.
Theorem span_value choices initial whole start current:
 span choices initial whole start current ->
 Store.acc 51288%num(A.lane_store(E.actual choices current))=Store.acc 51288%num(A.lane_store(E.actual choices start)).
Proof.
 move=>Path. induction Path as[|before after records Path IH Execution Link Waiting];first reflexivity.
 exact(Logic.eq_trans(actual_link choices initial whole before after records Execution Link Waiting)IH).
Qed.
Theorem emission choices initial whole start current:
 span choices initial whole start current ->waiting(A.lane_store(E.actual choices current)) ->
 Store.acc 46488%num(A.lane_store(E.actual choices current))=[::false] ->
 Store.acc 51299%num(A.lane_store(E.actual choices current))=C.fit(Fuint 39)(Store.acc 51288%num(A.lane_store(E.actual choices start))).
Proof.
 move=>Path[State|State]Mask.
 - rewrite(X.waiting2_pc(E.actual choices current)State Mask)(span_value choices initial whole start current Path). reflexivity.
 - rewrite(W.waiting3_first_pc(E.actual choices current)State Mask)(span_value choices initial whole start current Path). reflexivity.
Qed.
Theorem from_extra_cursor choices initial whole cursor first current:
 E.link Q.LoadQueue choices initial whole cursor first ->
 Store.acc 51294%num(A.lane_store(E.actual choices cursor))=from_nat 2 1 ->
 Store.acc 51292%num(A.lane_store(E.actual choices cursor))=from_nat 3 6 ->
 Store.acc 51324%num(A.lane_store(E.actual choices cursor))=[::false] ->
 Store.acc 46570%num(A.lane_store(E.actual choices cursor))=[::true] ->
 Store.acc 46488%num(A.lane_store(E.actual choices cursor))=[::false] ->
 is_zero(Store.acc 46571%num(A.lane_store(E.actual choices cursor)))=true ->
 span choices initial whole first current ->waiting(A.lane_store(E.actual choices current)) ->
 Store.acc 46488%num(A.lane_store(E.actual choices current))=[::false] ->
 Store.acc 51299%num(A.lane_store(E.actual choices current))=
 C.fit(Fuint 39)(Store.acc 51299%num(A.lane_store(E.actual choices cursor))).
Proof.
 move=>Link State Offset Ordinary Input Mask Reset Path Waiting Unmasked.
 have[_[Saved Entered]]:=IBFExtraSixActualCarry.IBFExtraSixActualCarry.actual_step choices initial whole cursor first Link State Offset Ordinary Input Mask Reset.
 rewrite(emission choices initial whole first current Path Waiting Unmasked)Saved Fit.fit_idempotent. reflexivity.
Qed.
Print Assumptions from_extra_cursor.
End IBFWaitingPCRHold.
