From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require IBFExtraWaitingPCSources IBFCarryPCWaitingEmission IBFCarryPCOwnerHistory IBFCarrySameRunPrefix IBFExtraSixActualCarry.
Module IBFWaitingPCRHold.









Definition waiting store:Prop:=Store.acc 51294%num store=from_nat 2 2 \/Store.acc 51294%num store=from_nat 2 3.
Lemma no_overwrite{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 waiting(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) ->IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=false.
Proof.
 move=>[State|State].
 - have G0:=IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.compare_state view 51345%num 0 2(76,101)(erefl _)(erefl true)State.
   have G1:=IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.compare_state view 51363%num 1 2(76,123)(erefl _)(erefl true)State.
   by rewrite /IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite G0 G1 /= andbF.
 - have G0:=IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.compare_state view 51345%num 0 3(76,101)(erefl _)(erefl true)State.
   have G1:=IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.compare_state view 51363%num 1 3(76,123)(erefl _)(erefl true)State.
   by rewrite /IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite G0 G1 /= andbF.
Qed.
Lemma current_fitted choices initial whole current records:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51288%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=
 Store.acc 51288%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
Proof.
 move=>Execution.
 have[source[History Support]]:=IBFCarrySameRunPrefix.IBFCarrySameRunPrefix.actual_prefix choices initial whole current records Execution.
 rewrite(IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.current_value choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)source(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)History).
 exact(IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.fitted source).
Qed.
Theorem actual_link choices initial whole before after records:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 waiting(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)) ->
 Store.acc 51288%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=Store.acc 51288%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)).
Proof.
 move=>Execution Link Waiting.
 have Fitted:=current_fitted choices initial whole before records Execution.
 have Hold:=IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.actual_next(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before).
 rewrite(no_overwrite(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)Waiting)in Hold.
 destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace].
 rewrite(NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 51288%num 39 46572%num NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_prefix NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_suffix(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_split NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_after NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_pending_frame)Hold.
 exact Fitted.
Qed.
(* Every intermediate edge is a real link in the same initialized whole
   execution. Reset or a state change may stop the span; none is ruled out. *)
Inductive span choices initial whole(start:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices->Prop:=
| here:span choices initial whole start start
| step:forall before after records,
 span choices initial whole start before ->NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->waiting(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)) ->
 span choices initial whole start after.
Theorem span_value choices initial whole start current:
 span choices initial whole start current ->
 Store.acc 51288%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=Store.acc 51288%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices start)).
Proof.
 move=>Path. induction Path as[|before after records Path IH Execution Link Waiting];first reflexivity.
 exact(Logic.eq_trans(actual_link choices initial whole before after records Execution Link Waiting)IH).
Qed.
Theorem emission choices initial whole start current:
 span choices initial whole start current ->waiting(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)) ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::false] ->
 Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51288%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices start))).
Proof.
 move=>Path[State|State]Mask.
 - rewrite(IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.waiting2_pc(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)State Mask)(span_value choices initial whole start current Path). reflexivity.
 - rewrite(NutProof.IBFCarryPCWaitingEmission.IBFCarryPCWaitingEmission.waiting3_first_pc(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)State Mask)(span_value choices initial whole start current Path). reflexivity.
Qed.
Theorem from_extra_cursor choices initial whole cursor first current:
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole cursor first ->
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices cursor))=from_nat 2 1 ->
 Store.acc 51292%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices cursor))=from_nat 3 6 ->
 Store.acc 51324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices cursor))=[::false] ->
 Store.acc 46570%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices cursor))=[::true] ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices cursor))=[::false] ->
 is_zero(Store.acc 46571%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices cursor)))=true ->
 span choices initial whole first current ->waiting(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)) ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::false] ->
 Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=
 firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices cursor))).
Proof.
 move=>Link State Offset Ordinary Input Mask Reset Path Waiting Unmasked.
 have[_[Saved Entered]]:=IBFExtraSixActualCarry.IBFExtraSixActualCarry.actual_step choices initial whole cursor first Link State Offset Ordinary Input Mask Reset.
 rewrite(emission choices initial whole first current Path Waiting Unmasked)Saved NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Print Assumptions from_extra_cursor.
End IBFWaitingPCRHold.
