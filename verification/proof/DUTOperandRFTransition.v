From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane DUTOperandRFHoldRegister DUTOperandRFWriteRegister DUTOperandRFNonmatchingRegister DUTOperandRFResetRegister WBUControlFields DUTAdd64Cone.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Theorem rs1_register_transition choices phase previous inputs states
 (view:V.edge_view choices phase previous inputs states) :
 size(Store.acc (45960%num)(L.lane_store view))=64 ->
 Store.acc (45960%num)(C.next_registers(V.view_state view)) =
 (if is_zero(Store.acc (8144%num)(L.lane_store view)) then
   if is_zero(Store.acc (8029%num)(L.lane_store view)) then Store.acc (45960%num)(L.lane_store view)
   else if Store.acc (8027%num)(L.lane_store view) == from_nat 5 2
        then C.fit (Fuint 64)(Store.acc (8025%num)(L.lane_store view))
        else Store.acc (45960%num)(L.lane_store view)
  else from_nat 64 0).
Proof.
 move=> Width.
 have DestinationWidth : size(Store.acc (8027%num)(L.lane_store view))=5.
 { rewrite (WBUControlFields.WBUControlFields.observed_dest view).
   by rewrite dut_fit_uint_low size_low. }
 case Reset:(is_zero(Store.acc (8144%num)(L.lane_store view))).
 - case Write:(is_zero(Store.acc (8029%num)(L.lane_store view))).
   + exact (next_rs1_disabled_hold choices phase previous inputs states view Width Reset Write).
   + case Destination:(Store.acc (8027%num)(L.lane_store view) == from_nat 5 2).
     * move/eqP:Destination=>Destination.
       exact (next_rs1_enabled_write choices phase previous inputs states view Destination Reset Write).
     * have Different:Store.acc (8027%num)(L.lane_store view) <> from_nat 5 2.
       { move=> Equal. rewrite Equal eqxx in Destination. discriminate. }
       exact (next_rs1_different_destination_hold choices phase previous inputs states view Width Reset DestinationWidth Different).
 - exact (next_rs1_reset_zero choices phase previous inputs states view Reset).
Qed.
Print Assumptions rs1_register_transition.
Theorem rs2_register_transition choices phase previous inputs states
 (view:V.edge_view choices phase previous inputs states) :
 size(Store.acc (45957%num)(L.lane_store view))=64 ->
 Store.acc (45957%num)(C.next_registers(V.view_state view)) =
 (if is_zero(Store.acc (8144%num)(L.lane_store view)) then
   if is_zero(Store.acc (8029%num)(L.lane_store view)) then Store.acc (45957%num)(L.lane_store view)
   else if Store.acc (8027%num)(L.lane_store view) == from_nat 5 3
        then C.fit (Fuint 64)(Store.acc (8025%num)(L.lane_store view))
        else Store.acc (45957%num)(L.lane_store view)
  else from_nat 64 0).
Proof.
 move=> Width.
 have DestinationWidth : size(Store.acc (8027%num)(L.lane_store view))=5.
 { rewrite (WBUControlFields.WBUControlFields.observed_dest view).
   by rewrite dut_fit_uint_low size_low. }
 case Reset:(is_zero(Store.acc (8144%num)(L.lane_store view))).
 - case Write:(is_zero(Store.acc (8029%num)(L.lane_store view))).
   + exact (next_rs2_disabled_hold choices phase previous inputs states view Width Reset Write).
   + case Destination:(Store.acc (8027%num)(L.lane_store view) == from_nat 5 3).
     * move/eqP:Destination=>Destination.
       exact (next_rs2_enabled_write choices phase previous inputs states view Destination Reset Write).
     * have Different:Store.acc (8027%num)(L.lane_store view) <> from_nat 5 3.
       { move=> Equal. rewrite Equal eqxx in Destination. discriminate. }
       exact (next_rs2_different_destination_hold choices phase previous inputs states view Width Reset DestinationWidth Different).
 - exact (next_rs2_reset_zero choices phase previous inputs states view Reset).
Qed.
Print Assumptions rs2_register_transition.
