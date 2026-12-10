From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTMemoryReportOwnerFlagsHistory MemoryQueueAcceptedReportConditions.
Module DUTMemoryReportCurrentOwner.
Module H:=DUTMemoryReportWidthOwnerHistory.DUTMemoryReportWidthOwnerHistory.
Module O:=DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.
Module G:=DUTMemoryReportFlagsOwnerStep.DUTMemoryReportFlagsOwnerStep.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module W:=DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.
Module B:=DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Local Opaque NutCoreModel.lo_module_0_stmts C.pending C.reg_ids C.type_env.
Lemma current_owner_facts choices k previous entry phase inputs states
 (view:V.edge_view choices phase previous inputs states) :
 H.history choices k previous entry ->
 O.correspondence (Store.acc (5%num)(L.lane_store view)) entry /\
 G.flags_owned (L.lane_store view) entry.
Proof.
 move=> History.
 have [old [Root Width]]:=H.history_width choices k previous entry History.
 have [flags [FlagRoot [Canonical Owned]]]:=DUTMemoryReportOwnerFlagsHistory.DUTMemoryReportOwnerFlagsHistory.history_flags choices k previous entry History.
 rewrite Root in FlagRoot. inversion FlagRoot; subst flags.
 have CarryWidth:=L.lane_current_carry view (W.reg W.Width) (W.width W.Width) (W.clock W.Width)
 (W.decl_prefix W.Width) (W.decl_suffix W.Width) old Root (W.decl_split W.Width)
 (W.decl_after W.Width) (DUTMemoryReportWidthEdge.DUTMemoryReportWidthEdge.pending_frame W.Width).
 change (Store.acc (5%num)(L.lane_store view)=Store.acc (5%num)(C.next_registers old)) in CarryWidth.
 have CarryRead:=L.lane_current_carry view (B.reg B.ReadFlag) (B.width B.ReadFlag) (B.clock B.ReadFlag)
 (B.decl_prefix B.ReadFlag) (B.decl_suffix B.ReadFlag) old Root (B.decl_split B.ReadFlag)
 (B.decl_after B.ReadFlag) (DUTMemoryReportFlagsCarry.DUTMemoryReportFlagsCarry.pending_frame B.ReadFlag).
 change (Store.acc (13%num)(L.lane_store view)=Store.acc (13%num)(C.next_registers old)) in CarryRead.
 have CarryWrite:=L.lane_current_carry view (B.reg B.WriteFlag) (B.width B.WriteFlag) (B.clock B.WriteFlag)
 (B.decl_prefix B.WriteFlag) (B.decl_suffix B.WriteFlag) old Root (B.decl_split B.WriteFlag)
 (B.decl_after B.WriteFlag) (DUTMemoryReportFlagsCarry.DUTMemoryReportFlagsCarry.pending_frame B.WriteFlag).
 change (Store.acc (11%num)(L.lane_store view)=Store.acc (11%num)(C.next_registers old)) in CarryWrite.
 split.
 - rewrite CarryWidth. exact Width.
 - unfold G.flags_owned. move=> Empty. rewrite CarryRead CarryWrite. exact (Owned Empty).
Qed.
Theorem accepted_has_owner q choices k p0 p1 older i0 s0 i1 s1 entry
 (before:V.edge_view choices p0 older i0 s0) (after:V.edge_view choices p1 s0 i1 s1) :
 H.history choices k s0 entry ->
 is_zero(Store.acc (Q.enq_fire_wire q)(L.lane_store after))=false ->
 exists id write source,entry=Some(id,(write,source)) /\
 Store.acc (5%num)(L.lane_store after)=O.captured_width write source.
Proof.
 move=> History Enabled.
 have [Width Owned]:=current_owner_facts choices k s0 entry p1 i1 s1 after History.
 destruct entry as [[id [write source]]|].
 - exists id,write,source. split; first reflexivity. exact (Width id write source erefl).
 - have [NoRead NoWrite]:=Owned erefl.
   have [Response Flags]:=MemoryQueueAcceptedReportConditions.MemoryQueueAcceptedReportConditions.accepted_conditions q choices p0 p1 older i0 s0 i1 s1 before after Enabled.
   destruct q.
   + rewrite NoRead in Flags. discriminate Flags.
   + have Bad:=proj2 Flags. rewrite NoWrite in Bad. discriminate Bad.
Qed.
Print Assumptions accepted_has_owner.
End DUTMemoryReportCurrentOwner.
