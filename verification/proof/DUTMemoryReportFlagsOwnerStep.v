From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTMemoryReportFlagsEdge DUTMemoryReportWidthOwnerStep.
Module DUTMemoryReportFlagsOwnerStep.





Definition flags_owned (store:Store.t)(entry:NutProof.DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.owner) :=
 entry=None -> Store.acc (13%num) store=[::false] /\ Store.acc (11%num) store=[::false].
Theorem next_flags_owned {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id entry r w :
 Store.acc (13%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::r] ->
 Store.acc (11%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::w] ->
 flags_owned (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) entry ->
 flags_owned (firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))(NutProof.DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.advance id (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) entry).
Proof.
 move=> Read Write Old.
 have [Tr [Tw [Er [Ew Rest]]]]:=DUTMemoryReportFlags.DUTMemoryReportFlags.flag_and_report_nodes choices phase previous inputs states view r w Read Write.
 cbn zeta in Er,Ew.
 have Nr:=DUTMemoryReportFlagsEdge.DUTMemoryReportFlagsEdge.flag_next view NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.ReadFlag _ Tr Er.
 have Nw:=DUTMemoryReportFlagsEdge.DUTMemoryReportFlagsEdge.flag_next view NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.WriteFlag _ Tw Ew.
 cbn [NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.reg] in Nr,Nw.
 unfold flags_owned. move=> Empty. rewrite Nr Nw.
 unfold NutProof.DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.advance in Empty.
 case Normal:(is_zero(Store.acc (2%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) in Empty |- *; last by split.
 case ReadRequest:(is_zero(Store.acc (1835%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) in Empty |- *; last discriminate Empty.
 case WriteRequest:(is_zero(Store.acc (1852%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) in Empty |- *; last discriminate Empty.
 have [NoRead NoWrite]:=Old Empty.
 rewrite Read in NoRead. rewrite Write in NoWrite.
 have R:r=false by inversion NoRead.
 have W:w=false by inversion NoWrite.
 rewrite R W !andbF. split; reflexivity.
Qed.
Print Assumptions next_flags_owned.
End DUTMemoryReportFlagsOwnerStep.
