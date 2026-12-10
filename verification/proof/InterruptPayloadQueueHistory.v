(* Metadata bundle: fields0..11 are real intrVec11..0; fields12..15 retain exceptionVec3..0 as unused spare lanes. Transport uses the original SAME queue origin/EXFunctionHistory, never a new alignment map. *)
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import InterruptPayloadQueueOriginInitial DUTQueuePacketExecution DUTQueuePacketOriginHistory.
Module InterruptPayloadQueueHistory.
Import DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.
Definition field_value field origin : bits := LoCircuit.LoCircuit.fit (Fuint (InterruptPayloadQueueSelectionBindings.InterruptPayloadQueueSelectionBindings.width field))
 (match origin with
 | Cleared => nseq (InterruptPayloadQueueSelectionBindings.InterruptPayloadQueueSelectionBindings.width field) false
 | InputPacket _ second store => Store.acc (if second then InterruptPayloadQueueWrite.InterruptPayloadQueueWrite.input1_field field else InterruptPayloadQueueWrite.InterruptPayloadQueueWrite.input0_field field) store end).

Definition correspondence store (origins:nat -> packet_origin) :=
 forall position field, position < 4 -> field < 16 ->
 Store.acc (InterruptPayloadQueueSelectionBindings.InterruptPayloadQueueSelectionBindings.source field position) store=field_value field (origins position).
Lemma first_correspondence choices initial_inputs initial k inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) initial inputs states) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0] (0%num) [::] [::] initial_inputs true=Some initial ->
 correspondence (ActualRegisterLane.ActualRegisterLane.lane_store view) (fun _=>Cleared).
Proof.
 intros Initialize position field Position Field.
 rewrite (InterruptPayloadQueueOriginInitial.InterruptPayloadQueueOriginInitial.first_packet_zero choices initial_inputs initial _ inputs states view Initialize position field Position Field).
 unfold field_value.
 change (zeros (InterruptPayloadQueueSelectionBindings.InterruptPayloadQueueSelectionBindings.width field)=LoCircuit.LoCircuit.fit (Fuint (InterruptPayloadQueueSelectionBindings.InterruptPayloadQueueSelectionBindings.width field)) (zeros (InterruptPayloadQueueSelectionBindings.InterruptPayloadQueueSelectionBindings.width field))).
 by rewrite DUTAdd64Cone.dut_fit_uint_low low_zeros.
Qed.
Lemma advance_correspondence choices k older i0 s0 i1 s1 origins
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k.+1) s0 i1 s1) :
 correspondence (ActualRegisterLane.ActualRegisterLane.lane_store v0) origins ->
 correspondence (ActualRegisterLane.ActualRegisterLane.lane_store v1) (advance k (ActualFlatEdgeView.ActualFlatEdgeView.view_types v0) (ActualRegisterLane.ActualRegisterLane.lane_store v0) origins).
Proof.
 intros Before position field Position Field.
 rewrite (InterruptPayloadQueueWrite.InterruptPayloadQueueWrite.actual_packet_write choices _ _ older i0 s0 i1 s1 v0 v1 position Position field Field).
 unfold advance.
 destruct (QueuePacketWriteSemantics.QueuePacketWriteSemantics.select position (ActualFlatEdgeView.ActualFlatEdgeView.view_types v0) (ActualRegisterLane.ActualRegisterLane.lane_store v0)); cbn [InterruptPayloadQueueWrite.InterruptPayloadQueueWrite.field_payload field_value].
 - rewrite (Before position field Position Field).
   exact (ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent _ _).
 - by rewrite from_natn0.
 - reflexivity.
 - reflexivity.
Qed.
Theorem history_correspondence choices k states origins :
 origin_history choices k states origins ->
 forall state, LoCircuit.LoCircuit.state_at [::] states=Some state ->
 correspondence (LoCircuit.LoCircuit.current_values state) origins.
Proof.
 intro History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 origins v0 v1 History IH Evaluate]; intros state Root.
 - have Same : state=ActualFlatEdgeView.ActualFlatEdgeView.view_state view.
   { have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite Root in Other. exact (Some_inj Other). }
   subst state. exact (first_correspondence choices initial_inputs initial k inputs states view Initialize).
 - have Same : state=ActualFlatEdgeView.ActualFlatEdgeView.view_state v1.
   { have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root v1. rewrite Root in Other. exact (Some_inj Other). }
   subst state. exact (advance_correspondence choices k older i0 s0 i1 s1 origins v0 v1 (IH _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root v0))).
Qed.
Print Assumptions history_correspondence.
End InterruptPayloadQueueHistory.
