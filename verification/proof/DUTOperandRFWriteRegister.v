From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTOperandRFBindings DUTOperandRFHoldNodeView DUTISUOperandFrontier DUTOperandRFWriteConeRs1 DUTOperandRFWriteConeRs2.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module B:=DUTOperandRFBindings.DUTOperandRFBindings.
Module C:=LoCircuit.LoCircuit.
Module Wrs1:=DUTOperandRFWriteConeRs1.DUTOperandRFWriteConeRs1.
Module Wrs2:=DUTOperandRFWriteConeRs2.DUTOperandRFWriteConeRs2.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Theorem next_rs1_enabled_write choices phase previous inputs states
 (view:V.edge_view choices phase previous inputs states) :
 Store.acc (8027%num)(L.lane_store view)=from_nat 5 2 ->
 is_zero(Store.acc (8144%num)(L.lane_store view))=true ->
 is_zero(Store.acc (8029%num)(L.lane_store view))=false ->
 Store.acc (45960%num)(C.next_registers(V.view_state view))=C.fit (Fuint 64)(Store.acc (8025%num)(L.lane_store view)).
Proof.
 move=> Destination Reset Write.
 have Types:=isu_operand_frontier_types_in_view choices phase previous inputs states view.
 have Typ:TE.vtyp (45960%num)(V.view_types view)=Fuint 64.
 { apply (proj1(List.Forall_forall _ _) Types ((45960%num),Fuint 64)).
   cbn[isu_operand_frontier_type_frontier List.In]; tauto. }
 have DestinationType:TE.vtyp (8027%num)(V.view_types view)=Fuint 5.
 { apply (proj1(List.Forall_forall _ _) Types ((8027%num),Fuint 5)).
   cbn[isu_operand_frontier_type_frontier List.In]; tauto. }
 have [word [Value Next]]:=L.lane_driver_value view (45960%num) 64 (8145%num)
 B.rs1_decl_prefix B.rs1_decl_suffix B.rs1_drive_prefix B.rs1_drive_suffix B.rs1_driver_body
 B.rs1_decl_split B.rs1_drive_split B.rs1_reg_member B.rs1_decl_before B.rs1_decl_after B.rs1_drive_after.
 rewrite Next.
 exact (Wrs1.rs1_enabled_write_value choices phase [::] (V.view_types view) (L.lane_store view) word
 (rs1_hold_nodes_in_view choices phase previous inputs states view) Typ DestinationType Value Reset Write Destination).
Qed.
Print Assumptions next_rs1_enabled_write.
Theorem next_rs2_enabled_write choices phase previous inputs states
 (view:V.edge_view choices phase previous inputs states) :
 Store.acc (8027%num)(L.lane_store view)=from_nat 5 3 ->
 is_zero(Store.acc (8144%num)(L.lane_store view))=true ->
 is_zero(Store.acc (8029%num)(L.lane_store view))=false ->
 Store.acc (45957%num)(C.next_registers(V.view_state view))=C.fit (Fuint 64)(Store.acc (8025%num)(L.lane_store view)).
Proof.
 move=> Destination Reset Write.
 have Types:=isu_operand_frontier_types_in_view choices phase previous inputs states view.
 have Typ:TE.vtyp (45957%num)(V.view_types view)=Fuint 64.
 { apply (proj1(List.Forall_forall _ _) Types ((45957%num),Fuint 64)).
   cbn[isu_operand_frontier_type_frontier List.In]; tauto. }
 have DestinationType:TE.vtyp (8027%num)(V.view_types view)=Fuint 5.
 { apply (proj1(List.Forall_forall _ _) Types ((8027%num),Fuint 5)).
   cbn[isu_operand_frontier_type_frontier List.In]; tauto. }
 have [word [Value Next]]:=L.lane_driver_value view (45957%num) 64 (8145%num)
 B.rs2_decl_prefix B.rs2_decl_suffix B.rs2_drive_prefix B.rs2_drive_suffix B.rs2_driver_body
 B.rs2_decl_split B.rs2_drive_split B.rs2_reg_member B.rs2_decl_before B.rs2_decl_after B.rs2_drive_after.
 rewrite Next.
 exact (Wrs2.rs2_enabled_write_value choices phase [::] (V.view_types view) (L.lane_store view) word
 (rs2_hold_nodes_in_view choices phase previous inputs states view) Typ DestinationType Value Reset Write Destination).
Qed.
Print Assumptions next_rs2_enabled_write.
