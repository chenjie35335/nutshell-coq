From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import DUTQueuePacketOriginHistory.
Module DUTQueuePacketOriginWitness.
Definition capture_event choices id second store : Prop :=
 exists older inputs states origins
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle id) older inputs states),
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices id states origins /\ store=ActualRegisterLane.ActualRegisterLane.lane_store view /\
 exists position, position < 4 /\
 QueuePacketWriteSemantics.QueuePacketWriteSemantics.select position (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view)=
 (if second then QueuePacketWriteSemantics.QueuePacketWriteSemantics.Input1 else QueuePacketWriteSemantics.QueuePacketWriteSemantics.Input0).
Theorem input_origin_has_actual_capture choices k states origins :
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices k states origins ->
 forall position id second store, position < 4 ->
 origins position=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket id second store ->
 id < k /\ capture_event choices id second store.
Proof.
 intro History.
 induction History as [initial_inputs initial k inputs states view Initialize Run |
 k older i0 s0 i1 s1 origins v0 v1 History IH Run].
 - intros position id second store Bound At. discriminate At.
 - intros position id second store Bound At.
   unfold DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance in At.
   destruct (QueuePacketWriteSemantics.QueuePacketWriteSemantics.select position (ActualFlatEdgeView.ActualFlatEdgeView.view_types v0) (ActualRegisterLane.ActualRegisterLane.lane_store v0)) eqn:Selected.
   + have [Earlier Event]:=IH position id second store Bound At.
     split; [exact (ltn_trans Earlier (ltnSn k))|exact Event].
   + discriminate At.
   + inversion At; subst id second store.
     split; first exact (ltnSn k).
     exists older,i0,s0,origins,v0. split; first exact History.
     split; first reflexivity. exists position. exact (conj Bound Selected).
   + inversion At; subst id second store.
     split; first exact (ltnSn k).
     exists older,i0,s0,origins,v0. split; first exact History.
     split; first reflexivity. exists position. exact (conj Bound Selected).
Qed.
Print Assumptions input_origin_has_actual_capture.
End DUTQueuePacketOriginWitness.
