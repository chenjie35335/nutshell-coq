From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import DUTQueuePacketOriginInitial DUTQueuePacketExecution.
Module DUTQueuePacketOriginHistory.
Inductive packet_origin := Cleared | InputPacket (cycle:nat) (second:bool) (store:Store.t).
Definition field_value field origin : bits := LoCircuit.LoCircuit.fit (Fuint (DUTQueuePacketSelectionBindings.DUTQueuePacketSelectionBindings.width field))
 (match origin with
 | Cleared => nseq (DUTQueuePacketSelectionBindings.DUTQueuePacketSelectionBindings.width field) false
 | InputPacket _ second store => Store.acc (if second then DUTQueuePacketWrite.DUTQueuePacketWrite.input1_field field else DUTQueuePacketWrite.DUTQueuePacketWrite.input0_field field) store end).
Definition advance k te store (origins:nat -> packet_origin) position :=
 match QueuePacketWriteSemantics.QueuePacketWriteSemantics.select position te store with
 | QueuePacketWriteSemantics.QueuePacketWriteSemantics.Keep => origins position
 | QueuePacketWriteSemantics.QueuePacketWriteSemantics.Zero => Cleared
 | QueuePacketWriteSemantics.QueuePacketWriteSemantics.Input0 => InputPacket k false store
 | QueuePacketWriteSemantics.QueuePacketWriteSemantics.Input1 => InputPacket k true store end.
Definition correspondence store (origins:nat -> packet_origin) :=
 forall position field, position < 4 -> field < 5 ->
 Store.acc (DUTQueuePacketSelectionBindings.DUTQueuePacketSelectionBindings.source field position) store=field_value field (origins position).
Inductive origin_history (choices:LoFormalExpr.LoFormalExpr.invalid_choices) : nat -> LoCircuit.LoCircuit.circuit_state -> (nat -> packet_origin) -> Prop :=
| origin_first : forall initial_inputs initial k inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) initial inputs states),
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0] (0%num) [::] [::] initial_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle k) 1 [::NutCoreModel.lo_module_0] (0%num) [::] initial inputs false=Some states ->
 origin_history choices k states (fun _=>Cleared)
| origin_next : forall k older i0 s0 i1 s1 origins
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k.+1) s0 i1 s1),
 origin_history choices k s0 origins ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle k.+1) 1 [::NutCoreModel.lo_module_0] (0%num) [::] s0 i1 false=Some s1 ->
 origin_history choices k.+1 s1 (advance k (ActualFlatEdgeView.ActualFlatEdgeView.view_types v0) (ActualRegisterLane.ActualRegisterLane.lane_store v0) origins).
Lemma first_correspondence choices initial_inputs initial k inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) initial inputs states) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0] (0%num) [::] [::] initial_inputs true=Some initial ->
 correspondence (ActualRegisterLane.ActualRegisterLane.lane_store view) (fun _=>Cleared).
Proof.
 intros Initialize position field Position Field.
 rewrite (DUTQueuePacketOriginInitial.DUTQueuePacketOriginInitial.first_packet_zero choices initial_inputs initial _ inputs states view Initialize position field Position Field).
 unfold field_value.
 change (zeros (DUTQueuePacketSelectionBindings.DUTQueuePacketSelectionBindings.width field)=LoCircuit.LoCircuit.fit (Fuint (DUTQueuePacketSelectionBindings.DUTQueuePacketSelectionBindings.width field)) (zeros (DUTQueuePacketSelectionBindings.DUTQueuePacketSelectionBindings.width field))).
 by rewrite DUTAdd64Cone.dut_fit_uint_low low_zeros.
Qed.
Lemma advance_correspondence choices k older i0 s0 i1 s1 origins
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k.+1) s0 i1 s1) :
 correspondence (ActualRegisterLane.ActualRegisterLane.lane_store v0) origins ->
 correspondence (ActualRegisterLane.ActualRegisterLane.lane_store v1) (advance k (ActualFlatEdgeView.ActualFlatEdgeView.view_types v0) (ActualRegisterLane.ActualRegisterLane.lane_store v0) origins).
Proof.
 intros Before position field Position Field.
 rewrite (DUTQueuePacketWrite.DUTQueuePacketWrite.actual_packet_write choices _ _ older i0 s0 i1 s1 v0 v1 position Position field Field).
 unfold advance.
 destruct (QueuePacketWriteSemantics.QueuePacketWriteSemantics.select position (ActualFlatEdgeView.ActualFlatEdgeView.view_types v0) (ActualRegisterLane.ActualRegisterLane.lane_store v0)); cbn [DUTQueuePacketWrite.DUTQueuePacketWrite.field_payload field_value].
 - rewrite (Before position field Position Field).
   exact (ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent _ _).
 - by rewrite from_natn0.
 - reflexivity.
 - reflexivity.
Qed.
Lemma execute_tail_origins choices samples :
 forall k previous inputs states final origins
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) previous inputs states),
 origin_history choices k states origins -> correspondence (ActualRegisterLane.ActualRegisterLane.lane_store view) origins ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices k.+1 [::NutCoreModel.lo_module_0] (0%num) samples states=Some final ->
 exists last state final_origins, LoCircuit.LoCircuit.state_at [::] final=Some state /\
 origin_history choices last final final_origins /\ correspondence (LoCircuit.LoCircuit.current_values state) final_origins.
Proof.
 induction samples as [|sample samples IH].
 - intros k previous inputs states final origins view History Corr Run.
   cbn [LoFormalCircuit.LoFormalCircuit.execute_samples] in Run. inversion Run; subst final.
   exists k,(ActualFlatEdgeView.ActualFlatEdgeView.view_state view),origins. exact (conj (ActualFlatEdgeView.ActualFlatEdgeView.view_root view) (conj History Corr)).
 - intros k previous inputs states final origins view History Corr Run.
   have [next [Evaluation Tail]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv choices k.+1 [::NutCoreModel.lo_module_0] (0%num) sample samples states final Run.
   have [after _]:=ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k.+1) states sample next Evaluation.
   apply (IH k.+1 states sample next final (advance k (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) origins) after).
   + exact (origin_next choices k previous inputs states sample next origins view after History Evaluation).
   + exact (advance_correspondence choices k previous inputs states sample next origins view after Corr).
   + exact Tail.
Qed.
Theorem execute_nonempty_samples_packet_origins choices initial_inputs initial k sample samples final :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0] (0%num) [::] [::] initial_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices k [::NutCoreModel.lo_module_0] (0%num) (sample::samples) initial=Some final ->
 exists last state origins, LoCircuit.LoCircuit.state_at [::] final=Some state /\
 origin_history choices last final origins /\ correspondence (LoCircuit.LoCircuit.current_values state) origins.
Proof.
 intros Initialize Run.
 have [states [Evaluation Tail]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv choices k [::NutCoreModel.lo_module_0] (0%num) sample samples initial final Run.
 have [view _]:=ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) initial sample states Evaluation.
 apply (execute_tail_origins choices samples k initial sample states final (fun _=>Cleared) view).
 - exact (origin_first choices initial_inputs initial k sample states view Initialize Evaluation).
 - exact (first_correspondence choices initial_inputs initial k sample states view Initialize).
 - exact Tail.
Qed.
Print Assumptions execute_nonempty_samples_packet_origins.
End DUTQueuePacketOriginHistory.
