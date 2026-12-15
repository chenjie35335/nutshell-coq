From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel MisaRegisterBindings ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module MisaRegisterStep.






Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Lemma misa_dut_next {choices phase previous inputs states}
 (view : NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (41911%num) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (firrtl.LoCircuit.LoCircuit.value NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_dut_driver_body (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
Proof.
 have [word [Value Next]] := NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view (41911%num) 64 (41545%num)
 NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_dut_decl_prefix NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_dut_decl_suffix NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_dut_drive_prefix NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_dut_drive_suffix
 NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_dut_driver_body NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_dut_decl_split NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_dut_drive_split NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_dut_is_reg
 NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_dut_decl_before NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_dut_decl_after NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_dut_drive_after.
 rewrite (firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_dut_driver_body choices phase [::] (firrtl.LoFormalExpr.LoFormalExpr.ConnectionBody (41911%num))
 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Logic.eq_refl) in Value.
 have Word := Some_inj Value. rewrite -Word in Next. exact Next.
Qed.
Print Assumptions misa_dut_next.
Lemma misa_delay_next {choices phase previous inputs states}
 (view : NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (41912%num) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (firrtl.LoCircuit.LoCircuit.value NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_delay_driver_body (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
Proof.
 have [word [Value Next]] := NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view (41912%num) 64 (41545%num)
 NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_delay_decl_prefix NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_delay_decl_suffix NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_delay_drive_prefix NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_delay_drive_suffix
 NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_delay_driver_body NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_delay_decl_split NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_delay_drive_split NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_delay_is_reg
 NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_delay_decl_before NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_delay_decl_after NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_delay_drive_after.
 rewrite (firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_delay_driver_body choices phase [::] (firrtl.LoFormalExpr.LoFormalExpr.ConnectionBody (41912%num))
 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Logic.eq_refl) in Value.
 have Word := Some_inj Value. rewrite -Word in Next. exact Next.
Qed.
Print Assumptions misa_delay_next.
Lemma misa_reference_next {choices phase previous inputs states}
 (view : NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (9697%num) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (firrtl.LoCircuit.LoCircuit.value NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_reference_driver_body (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
Proof.
 have [word [Value Next]] := NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view (9697%num) 64 (8903%num)
 NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_reference_decl_prefix NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_reference_decl_suffix NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_reference_drive_prefix NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_reference_drive_suffix
 NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_reference_driver_body NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_reference_decl_split NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_reference_drive_split NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_reference_is_reg
 NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_reference_decl_before NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_reference_decl_after NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_reference_drive_after.
 rewrite (firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_reference_driver_body choices phase [::] (firrtl.LoFormalExpr.LoFormalExpr.ConnectionBody (9697%num))
 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Logic.eq_refl) in Value.
 have Word := Some_inj Value. rewrite -Word in Next. exact Next.
Qed.
Print Assumptions misa_reference_next.
Lemma delay_capture {choices phase previous inputs states}
 (view : NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 size (Store.acc (41911%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = 64 ->
 Store.acc (41912%num) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 Store.acc (41911%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> Width. rewrite misa_delay_next.
 change (firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (41911%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = Store.acc (41911%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 exact (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Width).
Qed.
Print Assumptions delay_capture.
End MisaRegisterStep.
