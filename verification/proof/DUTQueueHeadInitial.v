From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane RFInitializationBase DUTQueueHeadBindings.
Module DUTQueueHeadInitial.
Theorem initial_head_zero choices inputs states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0]
 (0%num) [::] [::] inputs true=Some states ->
 exists state, LoCircuit.LoCircuit.state_at [::] states=Some state /\
 Store.acc (314%num) (LoCircuit.LoCircuit.current_values state)=[::false;false] /\
 Store.acc (314%num) (LoCircuit.LoCircuit.next_registers state)=[::false;false].
Proof.
 intro Run.
 exact (RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0] (0%num) [::] [::] inputs states
 NutCoreModel.lo_module_0_ports NutCoreModel.lo_module_0_stmts (314%num) 2 (60%num)
 DUTQueueHeadBindings.DUTQueueHeadBindings.head_decl_prefix DUTQueueHeadBindings.DUTQueueHeadBindings.head_decl_suffix Logic.eq_refl
 DUTQueueHeadBindings.DUTQueueHeadBindings.head_decl_split DUTQueueHeadBindings.DUTQueueHeadBindings.head_decl_after
 DUTQueueHeadBindings.DUTQueueHeadBindings.head_pending_frame Run).
Qed.
Theorem first_head_zero choices initial_inputs initial phase inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0]
 (0%num) [::] [::] initial_inputs true=Some initial ->
 Store.acc (314%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false].
Proof.
 intro Initialize.
 have [state [Root [_ Next]]]:=initial_head_zero choices initial_inputs initial Initialize.
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view (314%num) 2 (60%num)
 DUTQueueHeadBindings.DUTQueueHeadBindings.head_decl_prefix DUTQueueHeadBindings.DUTQueueHeadBindings.head_decl_suffix
 state Root DUTQueueHeadBindings.DUTQueueHeadBindings.head_decl_split DUTQueueHeadBindings.DUTQueueHeadBindings.head_decl_after
 DUTQueueHeadBindings.DUTQueueHeadBindings.head_pending_frame.
 exact (Logic.eq_trans Carry Next).
Qed.
Print Assumptions initial_head_zero.
Print Assumptions first_head_zero.
End DUTQueueHeadInitial.
