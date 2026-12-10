From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import DUTQueueFunctionOrigin DUTQueueFunctionInput.
Module DUTQueueFunctionOriginIssue.
Lemma history_packet_state choices k states origins :
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices k states origins ->
 forall state, LoCircuit.LoCircuit.state_at [::] states=Some state ->
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.correspondence
 (LoCircuit.LoCircuit.current_values state) origins /\
 exists slot, DUTQueuePacketExecution.DUTQueuePacketExecution.packet_inputs
 (LoCircuit.LoCircuit.current_values state) slot.
Proof.
 intro History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 origins v0 v1 History IH Evaluate]; intros state Root.
 - have Same : state=ActualFlatEdgeView.ActualFlatEdgeView.view_state view.
   { have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite Root in Other. exact (Some_inj Other). }
   subst state. split.
   + exact (DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.first_correspondence
       choices initial_inputs initial k inputs states view Initialize).
   + exists 0. split; first reflexivity. split.
     * exact (DUTQueuePacketInitial.DUTQueuePacketInitial.first_tail_zero
       choices initial_inputs initial (LoFormalExpr.LoFormalExpr.Cycle k) inputs states view Initialize).
     * exact (DUTQueuePacketInitial.DUTQueuePacketInitial.first_packet_inputs
       choices initial_inputs initial (LoFormalExpr.LoFormalExpr.Cycle k) inputs states view Initialize).
 - have Same : state=ActualFlatEdgeView.ActualFlatEdgeView.view_state v1.
   { have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root v1. rewrite Root in Other. exact (Some_inj Other). }
   subst state. have [Before _]:=IH _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root v0).
   split.
   + exact (DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance_correspondence
       choices k older i0 s0 i1 s1 origins v0 v1 Before).
   + have [slot [Bound [Index Fields]]]:=DUTQueuePacketIssue.DUTQueuePacketIssue.actual_packet_inputs
       choices (LoFormalExpr.LoFormalExpr.Cycle k) (LoFormalExpr.LoFormalExpr.Cycle k.+1)
       older i0 s0 i1 s1 v0 v1.
     exists slot. exact (conj Bound (conj Index Fields)).
Qed.
Theorem same_origin_instruction_function choices k older inputs states origins
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) older inputs states) :
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices k states origins ->
 exists slot, slot < 4 /\
 Store.acc (8378%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value 0 (origins slot) /\
 Store.acc (8336%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 DUTQueueFunctionOrigin.DUTQueueFunctionOrigin.field_value (origins slot).
Proof.
 intro History.
 have [Packets [slot [Bound [Index Fields]]]]:=history_packet_state choices k states origins History _
   (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Functions:=DUTQueueFunctionOrigin.DUTQueueFunctionOrigin.same_packet_history_functions
   choices k states origins History _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Member : List.In 0 DUTQueuePacketSelectionBindings.DUTQueuePacketSelectionBindings.fields.
 { cbn [DUTQueuePacketSelectionBindings.DUTQueuePacketSelectionBindings.fields iota List.In]; tauto. }
 have Instruction:=Fields 0 Member.
 exists slot. split; first exact Bound. split.
 - change (Store.acc (8378%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
   LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (DUTQueuePacketSelectionBindings.DUTQueuePacketSelectionBindings.source 0 slot)
   (ActualRegisterLane.ActualRegisterLane.lane_store view))) in Instruction.
   rewrite Instruction (Packets slot 0 Bound Logic.eq_refl).
   unfold DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value.
   exact (ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent _ _).
 - rewrite (DUTQueueFunctionInput.DUTQueueFunctionInput.selected_function_input view slot Bound Index)
   (Functions slot Bound).
   unfold DUTQueueFunctionOrigin.DUTQueueFunctionOrigin.field_value.
   exact (ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent _ _).
Qed.
Print Assumptions same_origin_instruction_function.
End DUTQueueFunctionOriginIssue.
