From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTMemoryReportFlagsEdge DUTMemoryReportWidthOwnerStep.
Module DUTMemoryReportFlagsOwnerStep.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module O:=DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.
Module B:=DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.
Definition flags_owned (store:Store.t)(entry:O.owner) :=
 entry=None -> Store.acc (13%num) store=[::false] /\ Store.acc (11%num) store=[::false].
Theorem next_flags_owned {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) id entry r w :
 Store.acc (13%num)(L.lane_store view)=[::r] ->
 Store.acc (11%num)(L.lane_store view)=[::w] ->
 flags_owned (L.lane_store view) entry ->
 flags_owned (C.next_registers(V.view_state view))(O.advance id (L.lane_store view) entry).
Proof.
 move=> Read Write Old.
 have [Tr [Tw [Er [Ew Rest]]]]:=DUTMemoryReportFlags.DUTMemoryReportFlags.flag_and_report_nodes choices phase previous inputs states view r w Read Write.
 cbn zeta in Er,Ew.
 have Nr:=DUTMemoryReportFlagsEdge.DUTMemoryReportFlagsEdge.flag_next view B.ReadFlag _ Tr Er.
 have Nw:=DUTMemoryReportFlagsEdge.DUTMemoryReportFlagsEdge.flag_next view B.WriteFlag _ Tw Ew.
 cbn [B.reg] in Nr,Nw.
 unfold flags_owned. move=> Empty. rewrite Nr Nw.
 unfold O.advance in Empty.
 case Normal:(is_zero(Store.acc (2%num)(L.lane_store view))) in Empty |- *; last by split.
 case ReadRequest:(is_zero(Store.acc (1835%num)(L.lane_store view))) in Empty |- *; last discriminate Empty.
 case WriteRequest:(is_zero(Store.acc (1852%num)(L.lane_store view))) in Empty |- *; last discriminate Empty.
 have [NoRead NoWrite]:=Old Empty.
 rewrite Read in NoRead. rewrite Write in NoWrite.
 have R:r=false by inversion NoRead.
 have W:w=false by inversion NoWrite.
 rewrite R W !andbF. split; reflexivity.
Qed.
Print Assumptions next_flags_owned.
End DUTMemoryReportFlagsOwnerStep.
