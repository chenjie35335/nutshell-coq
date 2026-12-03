From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTOperandRFBindings DUTOperandRFHoldNodeView DUTISUOperandFrontier DUTOperandRFNonmatchingConeRs1 DUTOperandRFNonmatchingConeRs2.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module B:=DUTOperandRFBindings.DUTOperandRFBindings.
Module C:=LoCircuit.LoCircuit.
Module Nrs1:=DUTOperandRFNonmatchingConeRs1.DUTOperandRFNonmatchingConeRs1.
Module Nrs2:=DUTOperandRFNonmatchingConeRs2.DUTOperandRFNonmatchingConeRs2.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Theorem next_rs1_different_destination_hold choices phase previous inputs states
 (view:V.edge_view choices phase previous inputs states) :
 size(Store.acc (45960%num)(L.lane_store view))=64 ->
 is_zero(Store.acc (8144%num)(L.lane_store view))=true ->
 size(Store.acc (8027%num)(L.lane_store view))=5 ->
 Store.acc (8027%num)(L.lane_store view) <> from_nat 5 2 ->
 Store.acc (45960%num)(C.next_registers(V.view_state view))=Store.acc (45960%num)(L.lane_store view).
Proof.
 move=> Width Reset DestinationWidth Different.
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
 exact (Nrs1.rs1_different_destination_holds choices phase [::] (V.view_types view) (L.lane_store view) word
 (rs1_hold_nodes_in_view choices phase previous inputs states view) Typ Width Value Reset DestinationType DestinationWidth Different).
Qed.
Print Assumptions next_rs1_different_destination_hold.
Theorem next_rs2_different_destination_hold choices phase previous inputs states
 (view:V.edge_view choices phase previous inputs states) :
 size(Store.acc (45957%num)(L.lane_store view))=64 ->
 is_zero(Store.acc (8144%num)(L.lane_store view))=true ->
 size(Store.acc (8027%num)(L.lane_store view))=5 ->
 Store.acc (8027%num)(L.lane_store view) <> from_nat 5 3 ->
 Store.acc (45957%num)(C.next_registers(V.view_state view))=Store.acc (45957%num)(L.lane_store view).
Proof.
 move=> Width Reset DestinationWidth Different.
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
 exact (Nrs2.rs2_different_destination_holds choices phase [::] (V.view_types view) (L.lane_store view) word
 (rs2_hold_nodes_in_view choices phase previous inputs states view) Typ Width Value Reset DestinationType DestinationWidth Different).
Qed.
Print Assumptions next_rs2_different_destination_hold.
