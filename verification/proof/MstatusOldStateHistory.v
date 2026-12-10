From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MstatusRegisterBindings MstatusRegisterStep MstatusRetiming MstatusPriorityUpdate MscratchHistoryFrames RFInitializationBase MscratchJointEffectHistory MstatusOldStateBindings ReferenceSretPermission ReferenceSretPermissionBindings ParameterizedRFTransitionCone.
Module MstatusOldStateHistory.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env nut_initial_known.
Lemma reference_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (9687%num)) nut_pending.
Proof. exact (MscratchHistoryFrames.MscratchHistoryFrames.initial_known_pending_frame _ MstatusRegisterBindings.MstatusRegisterBindings.mstatus_reference_initial_known). Qed.
Lemma initial_dut_zero choices initial_inputs initial :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] initial_inputs true=Some initial ->
 exists state, LoCircuit.LoCircuit.state_at [::] initial=Some state /\
 Store.acc (41901%num) (LoCircuit.LoCircuit.current_values state)=zeros 64 /\
 Store.acc (41901%num) (LoCircuit.LoCircuit.next_registers state)=zeros 64.
Proof.
 move=>Initialize.
 exact (RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] initial_inputs initial
 lo_module_0_ports lo_module_0_stmts (41901%num) 64 (41545%num)
 MstatusRegisterBindings.MstatusRegisterBindings.mstatus_dut_decl_prefix MstatusRegisterBindings.MstatusRegisterBindings.mstatus_dut_decl_suffix Logic.eq_refl
 MstatusRegisterBindings.MstatusRegisterBindings.mstatus_dut_decl_split MstatusRegisterBindings.MstatusRegisterBindings.mstatus_dut_decl_after MstatusRetiming.MstatusRetiming.dut_pending_frame Initialize).
Qed.
Lemma first_dut_zero choices initial_inputs initial phase inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] initial_inputs true=Some initial ->
 Store.acc (41901%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 64.
Proof.
 move=>Initialize. have [state [Root [_ Next]]]:=initial_dut_zero choices initial_inputs initial Initialize.
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view (41901%num) 64 (41545%num)
 MstatusRegisterBindings.MstatusRegisterBindings.mstatus_dut_decl_prefix MstatusRegisterBindings.MstatusRegisterBindings.mstatus_dut_decl_suffix
 state Root MstatusRegisterBindings.MstatusRegisterBindings.mstatus_dut_decl_split MstatusRegisterBindings.MstatusRegisterBindings.mstatus_dut_decl_after MstatusRetiming.MstatusRetiming.dut_pending_frame.
 exact (Logic.eq_trans Carry Next).
Qed.
Lemma initial_reference_zero choices initial_inputs initial :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] initial_inputs true=Some initial ->
 exists state, LoCircuit.LoCircuit.state_at [::] initial=Some state /\
 Store.acc (9687%num) (LoCircuit.LoCircuit.current_values state)=zeros 64 /\
 Store.acc (9687%num) (LoCircuit.LoCircuit.next_registers state)=zeros 64.
Proof.
 move=>Initialize.
 exact (RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] initial_inputs initial
 lo_module_0_ports lo_module_0_stmts (9687%num) 64 (8903%num)
 MstatusRegisterBindings.MstatusRegisterBindings.mstatus_reference_decl_prefix MstatusRegisterBindings.MstatusRegisterBindings.mstatus_reference_decl_suffix Logic.eq_refl
 MstatusRegisterBindings.MstatusRegisterBindings.mstatus_reference_decl_split MstatusRegisterBindings.MstatusRegisterBindings.mstatus_reference_decl_after reference_pending_frame Initialize).
Qed.
Lemma first_reference_zero choices initial_inputs initial phase inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] initial_inputs true=Some initial ->
 Store.acc (9687%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 64.
Proof.
 move=>Initialize. have [state [Root [_ Next]]]:=initial_reference_zero choices initial_inputs initial Initialize.
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view (9687%num) 64 (8903%num)
 MstatusRegisterBindings.MstatusRegisterBindings.mstatus_reference_decl_prefix MstatusRegisterBindings.MstatusRegisterBindings.mstatus_reference_decl_suffix
 state Root MstatusRegisterBindings.MstatusRegisterBindings.mstatus_reference_decl_split MstatusRegisterBindings.MstatusRegisterBindings.mstatus_reference_decl_after reference_pending_frame.
 exact (Logic.eq_trans Carry Next).
Qed.
Theorem first_old_states_zero choices initial_inputs initial phase inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] initial_inputs true=Some initial ->
 Store.acc (41901%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 64 /\
 Store.acc (9687%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 64.
Proof. move=>Initialize. split;[exact (first_dut_zero choices initial_inputs initial phase inputs states view Initialize)|exact (first_reference_zero choices initial_inputs initial phase inputs states view Initialize)]. Qed.
Theorem reference_adjacent_carry choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 Store.acc (9687%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))=
 Store.acc (9687%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)).
Proof.
 exact (ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 (9687%num) 64 (8903%num)
 MstatusRegisterBindings.MstatusRegisterBindings.mstatus_reference_decl_prefix MstatusRegisterBindings.MstatusRegisterBindings.mstatus_reference_decl_suffix
 (ActualFlatEdgeView.ActualFlatEdgeView.view_state v0) (ActualFlatEdgeView.ActualFlatEdgeView.view_root v0) MstatusRegisterBindings.MstatusRegisterBindings.mstatus_reference_decl_split MstatusRegisterBindings.MstatusRegisterBindings.mstatus_reference_decl_after reference_pending_frame).
Qed.
Theorem reference_adjacent_update choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 Store.acc (9687%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))=
 MstatusPriorityUpdate.MstatusPriorityUpdate.reference_next (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)).
Proof. by rewrite (reference_adjacent_carry choices p0 p1 older i0 s0 i1 s1 v0 v1) (MstatusPriorityUpdate.MstatusPriorityUpdate.actual_reference_next v0). Qed.
Theorem history_reference_width choices cycle states tokens origin events :
 MscratchJointEffectHistory.MscratchJointEffectHistory.history choices cycle states tokens origin events ->
 exists state, LoCircuit.LoCircuit.state_at [::] states=Some state /\ size (Store.acc (9687%num) (LoCircuit.LoCircuit.current_values state))=64.
Proof.
 move=>History. destruct History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens origin events v0 v1 History Evaluate].
 - exists (ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split;first exact (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
   by rewrite (first_reference_zero choices initial_inputs initial (LoFormalExpr.LoFormalExpr.Cycle k) inputs states view Initialize) size_zeros.
 - exists (ActualFlatEdgeView.ActualFlatEdgeView.view_state v1). split;first exact (ActualFlatEdgeView.ActualFlatEdgeView.view_root v1).
   by rewrite (reference_adjacent_carry choices (LoFormalExpr.LoFormalExpr.Cycle k) (LoFormalExpr.LoFormalExpr.Cycle k.+1) older i0 s0 i1 s1 v0 v1)
    (MstatusRegisterStep.MstatusRegisterStep.mstatus_reference_next v0) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Theorem actual_reference_old_field {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (14665%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (9687%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 have T9688:=ReferenceSretPermission.ReferenceSretPermission.field_type view (9688%num) (Fuint 64)
 ltac:(unfold ReferenceSretPermissionBindings.ReferenceSretPermissionBindings.fields;right;left;reflexivity).
 have Wire:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (9688%num) (9687%num) 64
 ltac:(apply MstatusOldStateBindings.MstatusOldStateBindings.pending;unfold MstatusOldStateBindings.MstatusOldStateBindings.statements;left;reflexivity) T9688.
 pose te:=ActualFlatEdgeView.ActualFlatEdgeView.view_types view. pose store:=LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14665%num) _ ltac:(apply MstatusOldStateBindings.MstatusOldStateBindings.pending;unfold MstatusOldStateBindings.MstatusOldStateBindings.statements;right;left;reflexivity).
 have [_ Saved]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (14665%num) _ Node Logic.eq_refl.
 change (Store.acc (14665%num) store=LoCircuit.LoCircuit.fit (TE.vtyp (9688%num) te) (Store.acc (9688%num) store)) in Saved.
 by rewrite T9688 Wire ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Saved.
Qed.
Theorem same_history_reference_old choices cycle states tokens origin events previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle cycle) previous inputs states) :
 MscratchJointEffectHistory.MscratchJointEffectHistory.history choices cycle states tokens origin events ->
 Store.acc (14665%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 Store.acc (9687%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)).
Proof.
 move=>History. have [state [Root Width]]:=history_reference_width choices cycle states tokens origin events History.
 rewrite (ActualFlatEdgeView.ActualFlatEdgeView.view_root view) in Root. have Same:=Some_inj Root. subst state.
 rewrite (actual_reference_old_field view). exact (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ Width).
Qed.
Print Assumptions first_old_states_zero.
Print Assumptions reference_adjacent_update.
Print Assumptions history_reference_width.
Print Assumptions same_history_reference_old.
End MstatusOldStateHistory.
