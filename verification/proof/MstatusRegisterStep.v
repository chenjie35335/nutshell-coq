From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require MstatusRegisterBindings ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module MstatusRegisterStep.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Lemma mstatus_dut_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (41901%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit (Fuint 64) (LoCircuit.LoCircuit.value MstatusRegisterBindings.MstatusRegisterBindings.mstatus_dut_driver_body
 (ActualRegisterLane.ActualRegisterLane.lane_store view) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
Proof.
 have [word [Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view (41901%num) 64 (41545%num)
 MstatusRegisterBindings.MstatusRegisterBindings.mstatus_dut_decl_prefix MstatusRegisterBindings.MstatusRegisterBindings.mstatus_dut_decl_suffix MstatusRegisterBindings.MstatusRegisterBindings.mstatus_dut_drive_prefix MstatusRegisterBindings.MstatusRegisterBindings.mstatus_dut_drive_suffix
 MstatusRegisterBindings.MstatusRegisterBindings.mstatus_dut_driver_body MstatusRegisterBindings.MstatusRegisterBindings.mstatus_dut_decl_split MstatusRegisterBindings.MstatusRegisterBindings.mstatus_dut_drive_split MstatusRegisterBindings.MstatusRegisterBindings.mstatus_dut_is_reg
 MstatusRegisterBindings.MstatusRegisterBindings.mstatus_dut_decl_before MstatusRegisterBindings.MstatusRegisterBindings.mstatus_dut_decl_after MstatusRegisterBindings.MstatusRegisterBindings.mstatus_dut_drive_after.
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value MstatusRegisterBindings.MstatusRegisterBindings.mstatus_dut_driver_body choices phase [::]
 (LoFormalExpr.LoFormalExpr.ConnectionBody (41901%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Logic.eq_refl) in Value.
 have Word:=Some_inj Value. by rewrite -Word in Next.
Qed.
Print Assumptions mstatus_dut_next.
Lemma mstatus_delay_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (41902%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit (Fuint 64) (LoCircuit.LoCircuit.value MstatusRegisterBindings.MstatusRegisterBindings.mstatus_delay_driver_body
 (ActualRegisterLane.ActualRegisterLane.lane_store view) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
Proof.
 have [word [Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view (41902%num) 64 (41545%num)
 MstatusRegisterBindings.MstatusRegisterBindings.mstatus_delay_decl_prefix MstatusRegisterBindings.MstatusRegisterBindings.mstatus_delay_decl_suffix MstatusRegisterBindings.MstatusRegisterBindings.mstatus_delay_drive_prefix MstatusRegisterBindings.MstatusRegisterBindings.mstatus_delay_drive_suffix
 MstatusRegisterBindings.MstatusRegisterBindings.mstatus_delay_driver_body MstatusRegisterBindings.MstatusRegisterBindings.mstatus_delay_decl_split MstatusRegisterBindings.MstatusRegisterBindings.mstatus_delay_drive_split MstatusRegisterBindings.MstatusRegisterBindings.mstatus_delay_is_reg
 MstatusRegisterBindings.MstatusRegisterBindings.mstatus_delay_decl_before MstatusRegisterBindings.MstatusRegisterBindings.mstatus_delay_decl_after MstatusRegisterBindings.MstatusRegisterBindings.mstatus_delay_drive_after.
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value MstatusRegisterBindings.MstatusRegisterBindings.mstatus_delay_driver_body choices phase [::]
 (LoFormalExpr.LoFormalExpr.ConnectionBody (41902%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Logic.eq_refl) in Value.
 have Word:=Some_inj Value. by rewrite -Word in Next.
Qed.
Print Assumptions mstatus_delay_next.
Lemma mstatus_reference_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (9687%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit (Fuint 64) (LoCircuit.LoCircuit.value MstatusRegisterBindings.MstatusRegisterBindings.mstatus_reference_driver_body
 (ActualRegisterLane.ActualRegisterLane.lane_store view) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
Proof.
 have [word [Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view (9687%num) 64 (8903%num)
 MstatusRegisterBindings.MstatusRegisterBindings.mstatus_reference_decl_prefix MstatusRegisterBindings.MstatusRegisterBindings.mstatus_reference_decl_suffix MstatusRegisterBindings.MstatusRegisterBindings.mstatus_reference_drive_prefix MstatusRegisterBindings.MstatusRegisterBindings.mstatus_reference_drive_suffix
 MstatusRegisterBindings.MstatusRegisterBindings.mstatus_reference_driver_body MstatusRegisterBindings.MstatusRegisterBindings.mstatus_reference_decl_split MstatusRegisterBindings.MstatusRegisterBindings.mstatus_reference_drive_split MstatusRegisterBindings.MstatusRegisterBindings.mstatus_reference_is_reg
 MstatusRegisterBindings.MstatusRegisterBindings.mstatus_reference_decl_before MstatusRegisterBindings.MstatusRegisterBindings.mstatus_reference_decl_after MstatusRegisterBindings.MstatusRegisterBindings.mstatus_reference_drive_after.
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value MstatusRegisterBindings.MstatusRegisterBindings.mstatus_reference_driver_body choices phase [::]
 (LoFormalExpr.LoFormalExpr.ConnectionBody (9687%num)) (ActualRegisterLane.ActualRegisterLane.lane_store view)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Logic.eq_refl) in Value.
 have Word:=Some_inj Value. by rewrite -Word in Next.
Qed.
Print Assumptions mstatus_reference_next.
End MstatusRegisterStep.
