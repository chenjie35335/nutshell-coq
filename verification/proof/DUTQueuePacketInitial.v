From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import DUTQueuePacketIssue RFInitializationBase DUTQueueTailBindings.
Module DUTQueuePacketInitial.
Import DUTQueuePacketSelectionBindings.DUTQueuePacketSelectionBindings.
Theorem initial_tail_zero choices inputs states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0]
 (0%num) [::] [::] inputs true=Some states ->
 exists state, LoCircuit.LoCircuit.state_at [::] states=Some state /\
 Store.acc (312%num) (LoCircuit.LoCircuit.current_values state)=[::false;false] /\
 Store.acc (312%num) (LoCircuit.LoCircuit.next_registers state)=[::false;false].
Proof.
 intro Run.
 exact (RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0] (0%num) [::] [::] inputs states
 NutCoreModel.lo_module_0_ports NutCoreModel.lo_module_0_stmts (312%num) 2 (60%num)
 DUTQueueTailBindings.DUTQueueTailBindings.tail_decl_prefix DUTQueueTailBindings.DUTQueueTailBindings.tail_decl_suffix Logic.eq_refl
 DUTQueueTailBindings.DUTQueueTailBindings.tail_decl_split DUTQueueTailBindings.DUTQueueTailBindings.tail_decl_after
 DUTQueueTailBindings.DUTQueueTailBindings.tail_pending_frame Run).
Qed.
Theorem first_tail_zero choices initial_inputs initial phase inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0]
 (0%num) [::] [::] initial_inputs true=Some initial ->
 Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false].
Proof.
 intro Initialize.
 have [state [Root [_ Next]]]:=initial_tail_zero choices initial_inputs initial Initialize.
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view (312%num) 2 (60%num)
 DUTQueueTailBindings.DUTQueueTailBindings.tail_decl_prefix DUTQueueTailBindings.DUTQueueTailBindings.tail_decl_suffix
 state Root DUTQueueTailBindings.DUTQueueTailBindings.tail_decl_split DUTQueueTailBindings.DUTQueueTailBindings.tail_decl_after
 DUTQueueTailBindings.DUTQueueTailBindings.tail_pending_frame.
 exact (Logic.eq_trans Carry Next).
Qed.
Theorem selected_input {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) slot field :
 slot < 4 -> Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 slot ->
 List.In field fields ->
 Store.acc (DUTQueuePacketIssue.DUTQueuePacketIssue.actual_input field)
 (ActualRegisterLane.ActualRegisterLane.lane_store view)=
 LoCircuit.LoCircuit.fit (Fuint (width field))
 (Store.acc (source field slot) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Bound Encoding Field.
 have Value:=DUTQueuePacketIssue.DUTQueuePacketIssue.selected_issue_field view field slot Field Bound Encoding.
 unfold DUTQueuePacketIssue.DUTQueuePacketIssue.actual_input. case: ifP=>[/eqP Zero|Nonzero].
 - subst field.
   change (Store.acc (8142%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=
    LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (source 0 slot) (ActualRegisterLane.ActualRegisterLane.lane_store view))) in Value.
   rewrite (DUTQueueInstructionLink.DUTQueueInstructionLink.instruction_link view) Value
    ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
   reflexivity.
 - exact Value.
Qed.
Theorem first_packet_inputs choices initial_inputs initial phase inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0]
 (0%num) [::] [::] initial_inputs true=Some initial ->
 forall field, List.In field fields ->
 Store.acc (DUTQueuePacketIssue.DUTQueuePacketIssue.actual_input field)
 (ActualRegisterLane.ActualRegisterLane.lane_store view)=
 LoCircuit.LoCircuit.fit (Fuint (width field))
 (Store.acc (source field 0) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Initialize field Field.
 exact (selected_input view 0 field (erefl true)
 (first_tail_zero choices initial_inputs initial phase inputs states view Initialize) Field).
Qed.
Print Assumptions initial_tail_zero.
Print Assumptions first_packet_inputs.
End DUTQueuePacketInitial.
