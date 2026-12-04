From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel MisaRegisterBindings ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module MisaRegisterStep.
Module C := LoCircuit.LoCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module A := ActualFlatEdgeView.ActualFlatEdgeView.
Module L := ActualRegisterLane.ActualRegisterLane.
Module B := MisaRegisterBindings.MisaRegisterBindings.
Module P := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Lemma misa_dut_next {choices phase previous inputs states}
 (view : A.edge_view choices phase previous inputs states) :
 Store.acc (41911%num) (C.next_registers (A.view_state view)) =
 C.fit (Fuint 64) (C.value B.misa_dut_driver_body (L.lane_store view) (A.view_types view)).
Proof.
 have [word [Value Next]] := L.lane_driver_value view (41911%num) 64 (41545%num)
 B.misa_dut_decl_prefix B.misa_dut_decl_suffix B.misa_dut_drive_prefix B.misa_dut_drive_suffix
 B.misa_dut_driver_body B.misa_dut_decl_split B.misa_dut_drive_split B.misa_dut_is_reg
 B.misa_dut_decl_before B.misa_dut_decl_after B.misa_dut_drive_after.
 rewrite (F.invalid_free_value B.misa_dut_driver_body choices phase [::] (F.ConnectionBody (41911%num))
 (L.lane_store view) (A.view_types view) Logic.eq_refl) in Value.
 have Word := Some_inj Value. rewrite -Word in Next. exact Next.
Qed.
Print Assumptions misa_dut_next.
Lemma misa_delay_next {choices phase previous inputs states}
 (view : A.edge_view choices phase previous inputs states) :
 Store.acc (41912%num) (C.next_registers (A.view_state view)) =
 C.fit (Fuint 64) (C.value B.misa_delay_driver_body (L.lane_store view) (A.view_types view)).
Proof.
 have [word [Value Next]] := L.lane_driver_value view (41912%num) 64 (41545%num)
 B.misa_delay_decl_prefix B.misa_delay_decl_suffix B.misa_delay_drive_prefix B.misa_delay_drive_suffix
 B.misa_delay_driver_body B.misa_delay_decl_split B.misa_delay_drive_split B.misa_delay_is_reg
 B.misa_delay_decl_before B.misa_delay_decl_after B.misa_delay_drive_after.
 rewrite (F.invalid_free_value B.misa_delay_driver_body choices phase [::] (F.ConnectionBody (41912%num))
 (L.lane_store view) (A.view_types view) Logic.eq_refl) in Value.
 have Word := Some_inj Value. rewrite -Word in Next. exact Next.
Qed.
Print Assumptions misa_delay_next.
Lemma misa_reference_next {choices phase previous inputs states}
 (view : A.edge_view choices phase previous inputs states) :
 Store.acc (9697%num) (C.next_registers (A.view_state view)) =
 C.fit (Fuint 64) (C.value B.misa_reference_driver_body (L.lane_store view) (A.view_types view)).
Proof.
 have [word [Value Next]] := L.lane_driver_value view (9697%num) 64 (8903%num)
 B.misa_reference_decl_prefix B.misa_reference_decl_suffix B.misa_reference_drive_prefix B.misa_reference_drive_suffix
 B.misa_reference_driver_body B.misa_reference_decl_split B.misa_reference_drive_split B.misa_reference_is_reg
 B.misa_reference_decl_before B.misa_reference_decl_after B.misa_reference_drive_after.
 rewrite (F.invalid_free_value B.misa_reference_driver_body choices phase [::] (F.ConnectionBody (9697%num))
 (L.lane_store view) (A.view_types view) Logic.eq_refl) in Value.
 have Word := Some_inj Value. rewrite -Word in Next. exact Next.
Qed.
Print Assumptions misa_reference_next.
Lemma delay_capture {choices phase previous inputs states}
 (view : A.edge_view choices phase previous inputs states) :
 size (Store.acc (41911%num) (L.lane_store view)) = 64 ->
 Store.acc (41912%num) (C.next_registers (A.view_state view)) =
 Store.acc (41911%num) (L.lane_store view).
Proof.
 move=> Width. rewrite misa_delay_next.
 change (C.fit (Fuint 64) (Store.acc (41911%num) (L.lane_store view)) = Store.acc (41911%num) (L.lane_store view)).
 exact (P.fit_at_width _ _ Width).
Qed.
Print Assumptions delay_capture.
End MisaRegisterStep.
