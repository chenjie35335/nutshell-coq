From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel MscratchRegisterBindings ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone RFWriteCone.
Module MscratchRegisterStep.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Lemma mscratch_dut_next {choices phase previous inputs states}
 (view : ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (41899%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 LoCircuit.LoCircuit.fit (Fuint 64) (LoCircuit.LoCircuit.value MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_driver_body (ActualRegisterLane.ActualRegisterLane.lane_store view) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
Proof.
 have [word [Value Next]] := ActualRegisterLane.ActualRegisterLane.lane_driver_value view (41899%num) 64 (41545%num)
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_prefix MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_suffix MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_drive_prefix MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_drive_suffix
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_driver_body MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_split MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_drive_split MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_is_reg
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_before MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_after MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_drive_after.
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_driver_body choices phase [::] (LoFormalExpr.LoFormalExpr.ConnectionBody (41899%num))
 (ActualRegisterLane.ActualRegisterLane.lane_store view) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Logic.eq_refl) in Value.
 have Word := Some_inj Value. rewrite -Word in Next. exact Next.
Qed.
Lemma mscratch_dut_reset {choices phase previous inputs states}
 (view : ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (41981%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 ->
 is_zero (Store.acc (41544%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = false ->
 Store.acc (41899%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 LoCircuit.LoCircuit.fit (Fuint 64) [:: false].
Proof.
 move=> Typ Reset. rewrite mscratch_dut_next.
 unfold MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_driver_body.
 rewrite RFWriteCone.RFWriteCone.value_mux.
 cbn [LoFirrtl.type_of_fexpr]. rewrite Typ !RFWriteCone.RFWriteCone.value_ref Reset.
 reflexivity.
Qed.
Lemma mscratch_dut_no_reset {choices phase previous inputs states}
 (view : ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (41981%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 ->
 is_zero (Store.acc (41544%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = true ->
 Store.acc (41899%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (41981%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Typ Reset. rewrite mscratch_dut_next.
 unfold MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_driver_body.
 rewrite RFWriteCone.RFWriteCone.value_mux.
 cbn [LoFirrtl.type_of_fexpr]. rewrite Typ !RFWriteCone.RFWriteCone.value_ref Reset.
 by rewrite /= zext0.
Qed.
Print Assumptions mscratch_dut_reset.
Print Assumptions mscratch_dut_no_reset.
Print Assumptions mscratch_dut_next.
Lemma mscratch_delay_next {choices phase previous inputs states}
 (view : ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (41900%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 LoCircuit.LoCircuit.fit (Fuint 64) (LoCircuit.LoCircuit.value MscratchRegisterBindings.MscratchRegisterBindings.mscratch_delay_driver_body (ActualRegisterLane.ActualRegisterLane.lane_store view) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
Proof.
 have [word [Value Next]] := ActualRegisterLane.ActualRegisterLane.lane_driver_value view (41900%num) 64 (41545%num)
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_delay_decl_prefix MscratchRegisterBindings.MscratchRegisterBindings.mscratch_delay_decl_suffix MscratchRegisterBindings.MscratchRegisterBindings.mscratch_delay_drive_prefix MscratchRegisterBindings.MscratchRegisterBindings.mscratch_delay_drive_suffix
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_delay_driver_body MscratchRegisterBindings.MscratchRegisterBindings.mscratch_delay_decl_split MscratchRegisterBindings.MscratchRegisterBindings.mscratch_delay_drive_split MscratchRegisterBindings.MscratchRegisterBindings.mscratch_delay_is_reg
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_delay_decl_before MscratchRegisterBindings.MscratchRegisterBindings.mscratch_delay_decl_after MscratchRegisterBindings.MscratchRegisterBindings.mscratch_delay_drive_after.
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value MscratchRegisterBindings.MscratchRegisterBindings.mscratch_delay_driver_body choices phase [::] (LoFormalExpr.LoFormalExpr.ConnectionBody (41900%num))
 (ActualRegisterLane.ActualRegisterLane.lane_store view) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Logic.eq_refl) in Value.
 have Word := Some_inj Value. rewrite -Word in Next. exact Next.
Qed.
Print Assumptions mscratch_delay_next.
Lemma mscratch_reference_next {choices phase previous inputs states}
 (view : ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (9683%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 LoCircuit.LoCircuit.fit (Fuint 64) (LoCircuit.LoCircuit.value MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_driver_body (ActualRegisterLane.ActualRegisterLane.lane_store view) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
Proof.
 have [word [Value Next]] := ActualRegisterLane.ActualRegisterLane.lane_driver_value view (9683%num) 64 (8903%num)
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_decl_prefix MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_decl_suffix MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_drive_prefix MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_drive_suffix
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_driver_body MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_decl_split MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_drive_split MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_is_reg
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_decl_before MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_decl_after MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_drive_after.
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_driver_body choices phase [::] (LoFormalExpr.LoFormalExpr.ConnectionBody (9683%num))
 (ActualRegisterLane.ActualRegisterLane.lane_store view) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Logic.eq_refl) in Value.
 have Word := Some_inj Value. rewrite -Word in Next. exact Next.
Qed.
Print Assumptions mscratch_reference_next.
Lemma delay_capture {choices phase previous inputs states}
 (view : ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 size (Store.acc (41899%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 64 ->
 Store.acc (41900%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 Store.acc (41899%num) (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> Width. rewrite mscratch_delay_next.
 change (LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (41899%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = Store.acc (41899%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
 exact (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Width).
Qed.
Print Assumptions delay_capture.
End MscratchRegisterStep.
