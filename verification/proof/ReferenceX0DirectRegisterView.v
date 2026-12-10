From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ReferenceX0Bindings ReferenceX0DirectInitialization ActualFlatEdgeView ActualRegisterLane.
Module ReferenceX0DirectRegisterView.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Definition driver : fexpr VarOrder.T :=
 @Emux VarOrder.T (@Eref VarOrder.T (8902%num)) (@Eref VarOrder.T (9915%num)) (@Eref VarOrder.T (9914%num)).
Theorem next_driver {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 exists word, LoFormalExpr.LoFormalExpr.formal_value choices phase [::] (LoFormalExpr.LoFormalExpr.ConnectionBody (9763%num))
 driver (ActualRegisterLane.ActualRegisterLane.lane_store view) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Some word /\
 Store.acc (9763%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = LoCircuit.LoCircuit.fit (Fuint 64) word.
Proof.
 exact (ActualRegisterLane.ActualRegisterLane.lane_driver_value view (9763%num) 64 (8903%num)
 ReferenceX0Bindings.ReferenceX0Bindings.declaration_prefix ReferenceX0Bindings.ReferenceX0Bindings.declaration_suffix ReferenceX0Bindings.ReferenceX0Bindings.drive_prefix ReferenceX0Bindings.ReferenceX0Bindings.drive_suffix driver
 ReferenceX0Bindings.ReferenceX0Bindings.declaration_split ReferenceX0Bindings.ReferenceX0Bindings.drive_split ReferenceX0Bindings.ReferenceX0Bindings.is_register ReferenceX0Bindings.ReferenceX0Bindings.declaration_before ReferenceX0Bindings.ReferenceX0Bindings.declaration_after ReferenceX0Bindings.ReferenceX0Bindings.drive_after).
Qed.
Theorem current_two_views choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 Store.acc (9763%num) (ActualRegisterLane.ActualRegisterLane.lane_store after) =
 Store.acc (9763%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state before)).
Proof.
 exact (ActualRegisterLane.ActualRegisterLane.lane_current_carry after (9763%num) 64 (8903%num)
 ReferenceX0Bindings.ReferenceX0Bindings.declaration_prefix ReferenceX0Bindings.ReferenceX0Bindings.declaration_suffix (ActualFlatEdgeView.ActualFlatEdgeView.view_state before) (ActualFlatEdgeView.ActualFlatEdgeView.view_root before)
 ReferenceX0Bindings.ReferenceX0Bindings.declaration_split ReferenceX0Bindings.ReferenceX0Bindings.declaration_after ReferenceX0DirectInitialization.ReferenceX0DirectInitialization.pending_frame).
Qed.
Theorem first_current_zero choices initial_inputs initial phase inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]
 (0%num) [::] [::] initial_inputs true = Some initial ->
 Store.acc (9763%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = nseq 64 false.
Proof.
 move=> Initialize.
 have [state [Root [_ Zero]]] := ReferenceX0DirectInitialization.ReferenceX0DirectInitialization.initial_zero choices initial_inputs initial Initialize.
 have Carry := ActualRegisterLane.ActualRegisterLane.lane_current_carry view (9763%num) 64 (8903%num)
 ReferenceX0Bindings.ReferenceX0Bindings.declaration_prefix ReferenceX0Bindings.ReferenceX0Bindings.declaration_suffix state Root ReferenceX0Bindings.ReferenceX0Bindings.declaration_split ReferenceX0Bindings.ReferenceX0Bindings.declaration_after ReferenceX0DirectInitialization.ReferenceX0DirectInitialization.pending_frame.
 by rewrite Carry Zero.
Qed.
Print Assumptions next_driver.
Print Assumptions current_two_views.
Print Assumptions first_current_zero.
End ReferenceX0DirectRegisterView.
