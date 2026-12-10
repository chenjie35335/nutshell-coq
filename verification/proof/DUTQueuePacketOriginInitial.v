From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import DUTQueuePacketWrite RFInitializationBase.
Module DUTQueuePacketOriginInitial.
Theorem first_lane_zero choices initial_inputs initial phase inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states) p :
 List.In p DUTQueuePacketWriteBindings.DUTQueuePacketWriteBindings.lanes ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0]
 (0%num) [::] [::] initial_inputs true=Some initial ->
 Store.acc (QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p) (ActualRegisterLane.ActualRegisterLane.lane_store view)=nseq (QueuePacketWriteSemantics.QueuePacketWriteSemantics.width p) false.
Proof.
 intros Member Initialize.
 have [_ After]:=DUTQueuePacketWriteFrames.DUTQueuePacketWriteFrames.lane_declaration_frames p Member.
 have [state [Root [_ Next]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0] (0%num) [::] [::] initial_inputs initial
 NutCoreModel.lo_module_0_ports NutCoreModel.lo_module_0_stmts (QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p) (QueuePacketWriteSemantics.QueuePacketWriteSemantics.width p) (60%num)
 (take (DUTQueuePacketWritePositions.DUTQueuePacketWritePositions.declaration_position p) NutCoreModel.lo_module_0_stmts)
 (drop (DUTQueuePacketWritePositions.DUTQueuePacketWritePositions.declaration_position p).+1 NutCoreModel.lo_module_0_stmts)
 Logic.eq_refl (DUTQueuePacketWriteRegisterView.DUTQueuePacketWriteRegisterView.lane_declaration_split p Member) After (DUTQueuePacketWriteFrames.DUTQueuePacketWriteFrames.lane_pending_frame p Member) Initialize.
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view (QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p) (QueuePacketWriteSemantics.QueuePacketWriteSemantics.width p) (60%num)
 (take (DUTQueuePacketWritePositions.DUTQueuePacketWritePositions.declaration_position p) NutCoreModel.lo_module_0_stmts)
 (drop (DUTQueuePacketWritePositions.DUTQueuePacketWritePositions.declaration_position p).+1 NutCoreModel.lo_module_0_stmts)
 state Root (DUTQueuePacketWriteRegisterView.DUTQueuePacketWriteRegisterView.lane_declaration_split p Member) After (DUTQueuePacketWriteFrames.DUTQueuePacketWriteFrames.lane_pending_frame p Member).
 exact (Logic.eq_trans Carry Next).
Qed.
Theorem first_packet_zero choices initial_inputs initial phase inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0]
 (0%num) [::] [::] initial_inputs true=Some initial ->
 forall position field, position < 4 -> field < 5 ->
 Store.acc (DUTQueuePacketSelectionBindings.DUTQueuePacketSelectionBindings.source field position) (ActualRegisterLane.ActualRegisterLane.lane_store view)=nseq (DUTQueuePacketSelectionBindings.DUTQueuePacketSelectionBindings.width field) false.
Proof.
 intros Initialize position field Position Field.
 have Member:=DUTQueuePacketWriteBindings.DUTQueuePacketWriteBindings.at_member field position Field Position.
 have [Reg [Width _]]:=DUTQueuePacketWrite.DUTQueuePacketWrite.lane_shape field position Field Position.
 have Zero:=first_lane_zero choices initial_inputs initial phase inputs states view _ Member Initialize.
 rewrite Reg Width in Zero. exact Zero.
Qed.
Print Assumptions first_packet_zero.
End DUTQueuePacketOriginInitial.
