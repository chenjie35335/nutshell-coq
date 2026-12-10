From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTMemoryReportFlagsOwnerStep.
Module DUTMemoryReportFlagKindsStep.
Module O:=DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.
Module B:=DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Definition flag_kinds(store:Store.t)(entry:O.owner):Prop :=
 match entry with
 |None=>Store.acc 13%num store=[::false] /\ Store.acc 11%num store=[::false]
 |Some(id,(write,source))=>
 (is_zero(Store.acc 13%num store)=false ->write=false) /\
 (is_zero(Store.acc 11%num store)=false ->write=true)
 end.
Theorem next_flag_kinds {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) id entry r w :
 Store.acc 13%num(L.lane_store view)=[::r] ->
 Store.acc 11%num(L.lane_store view)=[::w] ->
 flag_kinds(L.lane_store view)entry ->
 flag_kinds(C.next_registers(V.view_state view))(O.advance id(L.lane_store view)entry).
Proof.
 intros ReadWord WriteWord Old.
 have [Tr [Tw [Er [Ew Rest]]]]:=DUTMemoryReportFlags.DUTMemoryReportFlags.flag_and_report_nodes choices phase previous inputs states view r w ReadWord WriteWord.
 cbn zeta in Er,Ew.
 have Nr:=DUTMemoryReportFlagsEdge.DUTMemoryReportFlagsEdge.flag_next view B.ReadFlag _ Tr Er.
 have Nw:=DUTMemoryReportFlagsEdge.DUTMemoryReportFlagsEdge.flag_next view B.WriteFlag _ Tw Ew.
 cbn[B.reg] in Nr,Nw.
 fold(L.lane_store view) in Nr,Nw.
 unfold flag_kinds in Old|-*. unfold O.advance.
 rewrite Nr Nw. rewrite ReadWord WriteWord in Old.
 destruct entry as [[cycle [owner_write source]]|];[destruct owner_write|];destruct r,w;
 destruct(is_zero(Store.acc 2%num(L.lane_store view))),
 (is_zero(Store.acc 1835%num(L.lane_store view))),
 (is_zero(Store.acc 1852%num(L.lane_store view))),
 (is_zero(Store.acc 1808%num(L.lane_store view))).
 all:cbn in *;intuition congruence.
Qed.
Print Assumptions next_flag_kinds.
End DUTMemoryReportFlagKindsStep.
