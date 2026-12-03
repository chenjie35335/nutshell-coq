From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane ReferenceRFStateBindings
 RFWriteCone LoRFRegisterFacts DUTAdd64Cone OriginalX0Assertion OriginalALUAssertion.
Module ReferenceRFRegisterContracts.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma reference_rf_type {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In (identifier,Fuint 64) ReferenceRFStateBindings.ReferenceRFStateBindings.reference_rf_frontier -> TE.vtyp identifier (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
Proof.
 move=> Member.
 have Initial := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceRFStateBindings.ReferenceRFStateBindings.reference_rf_initial_types Member.
 have Full := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceRFStateBindings.ReferenceRFStateBindings.reference_rf_type_frames Member.
 cbn [fst snd] in Initial,Full. move/eqP: Initial => Initial.
 exact (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view identifier (Fuint 64) Initial Full).
Qed.
Lemma reference_zero_node {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink :
 List.In (@Snode VarOrder.T sink (@Econst VarOrder.T (Fuint 64) (nseq 64 false))) (LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 TE.vtyp sink (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 /\ Store.acc sink (ActualRegisterLane.ActualRegisterLane.lane_store view) = nseq 64 false.
Proof.
 move=> Member. have Equation := ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink _ Member.
 have [Typ Value] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ Equation Logic.eq_refl.
 change (TE.vtyp sink (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64) in Typ.
 change (Store.acc sink (ActualRegisterLane.ActualRegisterLane.lane_store view) = nseq 64 false) in Value.
 by split.
Qed.
Lemma x2_zero_in_view {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (9911%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 /\ Store.acc (9911%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = nseq 64 false.
Proof.
 apply reference_zero_node. apply snode_is_pending. rewrite -ReferenceRFStateBindings.ReferenceRFStateBindings.x2_zero_nth.
 exact (nth_list_member _ _ _ _ ReferenceRFStateBindings.ReferenceRFStateBindings.x2_zero_bound).
Qed.
Lemma x2_next_transition {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (9759%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 if is_zero (Store.acc (8902%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))
 then LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (9910%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) else nseq 64 false.
Proof.
 have [ZeroType ZeroValue] := x2_zero_in_view view.
 have PortType : TE.vtyp (9910%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
 { apply reference_rf_type. cbn [ReferenceRFStateBindings.ReferenceRFStateBindings.reference_rf_frontier List.In]; tauto. }
 have [word [Value Next]] := ActualRegisterLane.ActualRegisterLane.lane_driver_value view (9759%num) 64 (8903%num)
 ReferenceRFStateBindings.ReferenceRFStateBindings.x2_decl_prefix ReferenceRFStateBindings.ReferenceRFStateBindings.x2_decl_suffix ReferenceRFStateBindings.ReferenceRFStateBindings.x2_drive_prefix ReferenceRFStateBindings.ReferenceRFStateBindings.x2_drive_suffix ReferenceRFStateBindings.ReferenceRFStateBindings.x2_driver_body
 ReferenceRFStateBindings.ReferenceRFStateBindings.x2_decl_split ReferenceRFStateBindings.ReferenceRFStateBindings.x2_drive_split ReferenceRFStateBindings.ReferenceRFStateBindings.x2_is_reg ReferenceRFStateBindings.ReferenceRFStateBindings.x2_no_earlier_decl ReferenceRFStateBindings.ReferenceRFStateBindings.x2_no_later_decl ReferenceRFStateBindings.ReferenceRFStateBindings.x2_no_later_drive.
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value ReferenceRFStateBindings.ReferenceRFStateBindings.x2_driver_body choices phase [::] (LoFormalExpr.LoFormalExpr.ConnectionBody (9759%num))
 (ActualRegisterLane.ActualRegisterLane.lane_store view) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Logic.eq_refl) in Value.
 have Word := Some_inj Value. rewrite -Word in Next.
 unfold ReferenceRFStateBindings.ReferenceRFStateBindings.x2_driver_body in Next. rewrite RFWriteCone.RFWriteCone.value_mux in Next. cbn [LoFirrtl.type_of_fexpr] in Next.
 rewrite ZeroType PortType !RFWriteCone.RFWriteCone.value_ref in Next.
 case Reset: (is_zero (Store.acc (8902%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - rewrite Reset in Next. change (Store.acc (9759%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = LoCircuit.LoCircuit.fit (Fuint 64)
 (zext 0 (Store.acc (9910%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))) in Next. by rewrite zext0 in Next.
 - rewrite Reset ZeroValue in Next.
   change (Store.acc (9759%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = nseq 64 false) in Next. exact Next.
Qed.
Lemma x3_zero_in_view {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (9909%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 /\ Store.acc (9909%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = nseq 64 false.
Proof.
 apply reference_zero_node. apply snode_is_pending. rewrite -ReferenceRFStateBindings.ReferenceRFStateBindings.x3_zero_nth.
 exact (nth_list_member _ _ _ _ ReferenceRFStateBindings.ReferenceRFStateBindings.x3_zero_bound).
Qed.
Lemma x3_next_transition {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (9757%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 if is_zero (Store.acc (8902%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))
 then LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (9908%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) else nseq 64 false.
Proof.
 have [ZeroType ZeroValue] := x3_zero_in_view view.
 have PortType : TE.vtyp (9908%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
 { apply reference_rf_type. cbn [ReferenceRFStateBindings.ReferenceRFStateBindings.reference_rf_frontier List.In]; tauto. }
 have [word [Value Next]] := ActualRegisterLane.ActualRegisterLane.lane_driver_value view (9757%num) 64 (8903%num)
 ReferenceRFStateBindings.ReferenceRFStateBindings.x3_decl_prefix ReferenceRFStateBindings.ReferenceRFStateBindings.x3_decl_suffix ReferenceRFStateBindings.ReferenceRFStateBindings.x3_drive_prefix ReferenceRFStateBindings.ReferenceRFStateBindings.x3_drive_suffix ReferenceRFStateBindings.ReferenceRFStateBindings.x3_driver_body
 ReferenceRFStateBindings.ReferenceRFStateBindings.x3_decl_split ReferenceRFStateBindings.ReferenceRFStateBindings.x3_drive_split ReferenceRFStateBindings.ReferenceRFStateBindings.x3_is_reg ReferenceRFStateBindings.ReferenceRFStateBindings.x3_no_earlier_decl ReferenceRFStateBindings.ReferenceRFStateBindings.x3_no_later_decl ReferenceRFStateBindings.ReferenceRFStateBindings.x3_no_later_drive.
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value ReferenceRFStateBindings.ReferenceRFStateBindings.x3_driver_body choices phase [::] (LoFormalExpr.LoFormalExpr.ConnectionBody (9757%num))
 (ActualRegisterLane.ActualRegisterLane.lane_store view) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Logic.eq_refl) in Value.
 have Word := Some_inj Value. rewrite -Word in Next.
 unfold ReferenceRFStateBindings.ReferenceRFStateBindings.x3_driver_body in Next. rewrite RFWriteCone.RFWriteCone.value_mux in Next. cbn [LoFirrtl.type_of_fexpr] in Next.
 rewrite ZeroType PortType !RFWriteCone.RFWriteCone.value_ref in Next.
 case Reset: (is_zero (Store.acc (8902%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - rewrite Reset in Next. change (Store.acc (9757%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = LoCircuit.LoCircuit.fit (Fuint 64)
 (zext 0 (Store.acc (9908%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))) in Next. by rewrite zext0 in Next.
 - rewrite Reset ZeroValue in Next.
   change (Store.acc (9757%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = nseq 64 false) in Next. exact Next.
Qed.
Theorem reference_rf_current_two_views choices first_phase phase older first_inputs middle inputs states
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 Store.acc (9759%num) (ActualRegisterLane.ActualRegisterLane.lane_store after) = Store.acc (9759%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) /\
 Store.acc (9757%num) (ActualRegisterLane.ActualRegisterLane.lane_store after) = Store.acc (9757%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state before)).
Proof.
 split.
 - exact (ActualRegisterLane.ActualRegisterLane.lane_current_carry after (9759%num) 64 (8903%num) ReferenceRFStateBindings.ReferenceRFStateBindings.x2_decl_prefix ReferenceRFStateBindings.ReferenceRFStateBindings.x2_decl_suffix
 (ActualFlatEdgeView.ActualFlatEdgeView.view_state before) (ActualFlatEdgeView.ActualFlatEdgeView.view_root before) ReferenceRFStateBindings.ReferenceRFStateBindings.x2_decl_split ReferenceRFStateBindings.ReferenceRFStateBindings.x2_no_later_decl ReferenceRFStateBindings.ReferenceRFStateBindings.x2_pending_frame).
 - exact (ActualRegisterLane.ActualRegisterLane.lane_current_carry after (9757%num) 64 (8903%num) ReferenceRFStateBindings.ReferenceRFStateBindings.x3_decl_prefix ReferenceRFStateBindings.ReferenceRFStateBindings.x3_decl_suffix
 (ActualFlatEdgeView.ActualFlatEdgeView.view_state before) (ActualFlatEdgeView.ActualFlatEdgeView.view_root before) ReferenceRFStateBindings.ReferenceRFStateBindings.x3_decl_split ReferenceRFStateBindings.ReferenceRFStateBindings.x3_no_later_decl ReferenceRFStateBindings.ReferenceRFStateBindings.x3_pending_frame).
Qed.
Theorem reference_rf_reset_in_view {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (8902%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = false ->
 Store.acc (9759%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = nseq 64 false /\
 Store.acc (9757%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = nseq 64 false.
Proof. move=> Reset. by rewrite (x2_next_transition view) (x3_next_transition view) Reset. Qed.
Theorem reference_rf_actual_two_cycles choices first_phase phase older first_inputs middle inputs states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices first_phase 1 [::lo_module_0] (0%num) [::] older first_inputs false = Some middle ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (0%num) [::] middle inputs false = Some states ->
 exists before after, LoCircuit.LoCircuit.state_at [::] middle = Some before /\ LoCircuit.LoCircuit.state_at [::] states = Some after /\
 Store.acc (9759%num) (LoCircuit.LoCircuit.current_values after) = Store.acc (9759%num) (LoCircuit.LoCircuit.next_registers before) /\
 Store.acc (9757%num) (LoCircuit.LoCircuit.current_values after) = Store.acc (9757%num) (LoCircuit.LoCircuit.next_registers before) /\
 (is_zero (Store.acc (8902%num) (LoCircuit.LoCircuit.current_values before)) = false ->
 Store.acc (9759%num) (LoCircuit.LoCircuit.current_values after) = nseq 64 false /\ Store.acc (9757%num) (LoCircuit.LoCircuit.current_values after) = nseq 64 false).
Proof.
 move=> BeforeRun AfterRun.
 have [before _] := ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view choices first_phase older first_inputs middle BeforeRun.
 have [after _] := ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view choices phase middle inputs states AfterRun.
 have [Carry2 Carry3] := reference_rf_current_two_views choices first_phase phase older first_inputs middle inputs states before after.
 exists (ActualFlatEdgeView.ActualFlatEdgeView.view_state before),(ActualFlatEdgeView.ActualFlatEdgeView.view_state after).
 split; first exact (ActualFlatEdgeView.ActualFlatEdgeView.view_root before). split; first exact (ActualFlatEdgeView.ActualFlatEdgeView.view_root after).
 split; first exact Carry2. split; first exact Carry3.
 move=> Reset. have [Zero2 Zero3] := reference_rf_reset_in_view before Reset. exact (conj (eq_trans Carry2 Zero2) (eq_trans Carry3 Zero3)).
Qed.
Print Assumptions x2_next_transition.
Print Assumptions x3_next_transition.
Print Assumptions reference_rf_current_two_views.
Print Assumptions reference_rf_reset_in_view.
Print Assumptions reference_rf_actual_two_cycles.
End ReferenceRFRegisterContracts.
