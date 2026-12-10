From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import DUTQueueFUOriginInitial DUTQueuePacketOriginHistory.
Module DUTQueueFUOrigin.
Definition field_value (origin:DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.packet_origin) : bits :=
 LoCircuit.LoCircuit.fit (Fuint 3)
 (match origin with
 | DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.Cleared => nseq 3 false
 | DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket _ second store =>
   Store.acc (if second then (2917%num) else (3347%num)) store end).
Definition correspondence store origins := forall position, position < 4 ->
 Store.acc (DUTQueueFUSelectionBindings.DUTQueueFUSelectionBindings.source 0 position) store=
 field_value (origins position).
Lemma first_correspondence choices initial_inputs initial phase inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0]
 (0%num) [::] [::] initial_inputs true=Some initial ->
 correspondence (ActualRegisterLane.ActualRegisterLane.lane_store view)
 (fun _=>DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.Cleared).
Proof.
 intros Initialize position Position.
 rewrite (DUTQueueFUOriginInitial.DUTQueueFUOriginInitial.first_packet_zero
 choices initial_inputs initial phase inputs states view Initialize position 0 Position Logic.eq_refl).
 unfold field_value.
 change (zeros 3=LoCircuit.LoCircuit.fit (Fuint 3)(zeros 3)).
 by rewrite DUTAdd64Cone.dut_fit_uint_low low_zeros.
Qed.
Lemma advance_correspondence choices k older i0 s0 i1 s1 origins
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k.+1) s0 i1 s1) :
 correspondence (ActualRegisterLane.ActualRegisterLane.lane_store v0) origins ->
 correspondence (ActualRegisterLane.ActualRegisterLane.lane_store v1)
 (DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance k
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)
 (ActualRegisterLane.ActualRegisterLane.lane_store v0) origins).
Proof.
 intros Before position Position.
 rewrite (DUTQueueFUWrite.DUTQueueFUWrite.actual_packet_write choices _ _ older i0 s0 i1 s1
 v0 v1 position Position 0 Logic.eq_refl).
 unfold DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance.
 destruct (QueuePacketWriteSemantics.QueuePacketWriteSemantics.select position
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types v0) (ActualRegisterLane.ActualRegisterLane.lane_store v0));
 cbn [DUTQueueFUWrite.DUTQueueFUWrite.field_payload field_value].
 - rewrite (Before position Position).
   exact (ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent _ _).
 - by rewrite from_natn0.
 - reflexivity.
 - reflexivity.
Qed.
Theorem same_packet_history_functions choices k states origins :
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices k states origins ->
 forall state, LoCircuit.LoCircuit.state_at [::] states=Some state ->
 correspondence (LoCircuit.LoCircuit.current_values state) origins.
Proof.
 intro History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 origins v0 v1 History IH Evaluate]; intros state Root.
 - have Same : state=ActualFlatEdgeView.ActualFlatEdgeView.view_state view.
   { have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view.
     rewrite Root in Other. exact (Some_inj Other). }
   subst state. exact (first_correspondence choices initial_inputs initial _ inputs states view Initialize).
 - have Same : state=ActualFlatEdgeView.ActualFlatEdgeView.view_state v1.
   { have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root v1.
     rewrite Root in Other. exact (Some_inj Other). }
   subst state. exact (advance_correspondence choices k older i0 s0 i1 s1 origins v0 v1
     (IH _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root v0))).
Qed.
Print Assumptions same_packet_history_functions.
End DUTQueueFUOrigin.
