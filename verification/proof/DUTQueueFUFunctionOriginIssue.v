From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import DUTQueueFUOriginIssue DUTQueueFunctionOriginIssue.
Module DUTQueueFUFunctionOriginIssue.
Theorem same_origin_instruction_function_fu choices k older inputs states origins
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) older inputs states) :
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices k states origins ->
 exists slot, slot < 4 /\
 Store.acc (312%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 slot /\
 Store.acc (8378%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value 0 (origins slot) /\
 Store.acc (8336%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 DUTQueueFunctionOrigin.DUTQueueFunctionOrigin.field_value (origins slot) /\
 Store.acc (8337%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 DUTQueueFUOrigin.DUTQueueFUOrigin.field_value (origins slot).
Proof.
 intro History.
 have [Packets [slot [Bound [Index Fields]]]]:=DUTQueueFunctionOriginIssue.DUTQueueFunctionOriginIssue.history_packet_state
 choices k states origins History _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Functions:=DUTQueueFunctionOrigin.DUTQueueFunctionOrigin.same_packet_history_functions
 choices k states origins History _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have FUs:=DUTQueueFUOrigin.DUTQueueFUOrigin.same_packet_history_functions
 choices k states origins History _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Member : List.In 0 DUTQueuePacketSelectionBindings.DUTQueuePacketSelectionBindings.fields.
 { cbn [DUTQueuePacketSelectionBindings.DUTQueuePacketSelectionBindings.fields iota List.In];tauto. }
 have Instruction:=Fields 0 Member.
 exists slot. split; first exact Bound. split; first exact Index. split.
 - change (Store.acc (8378%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (DUTQueuePacketSelectionBindings.DUTQueuePacketSelectionBindings.source 0 slot)
 (ActualRegisterLane.ActualRegisterLane.lane_store view))) in Instruction.
 rewrite Instruction (Packets slot 0 Bound Logic.eq_refl).
 unfold DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value.
 exact (ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent _ _).
 - split.
   + rewrite (DUTQueueFunctionInput.DUTQueueFunctionInput.selected_function_input view slot Bound Index)
     (Functions slot Bound). unfold DUTQueueFunctionOrigin.DUTQueueFunctionOrigin.field_value.
     exact (ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent _ _).
   + rewrite (DUTQueueFUInput.DUTQueueFUInput.selected_function_input view slot Bound Index)
     (FUs slot Bound). unfold DUTQueueFUOrigin.DUTQueueFUOrigin.field_value.
     exact (ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent _ _).
Qed.
Print Assumptions same_origin_instruction_function_fu.
End DUTQueueFUFunctionOriginIssue.
