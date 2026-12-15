From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTMemoryReportOwnerFlagsHistory MemoryQueueAcceptedReportConditions.
Module DUTMemoryReportCurrentOwner.









Local Opaque NutCoreModel.lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Lemma current_owner_facts choices k previous entry phase inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 NutProof.DUTMemoryReportWidthOwnerHistory.DUTMemoryReportWidthOwnerHistory.history choices k previous entry ->
 NutProof.DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.correspondence (Store.acc (5%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) entry /\
 NutProof.DUTMemoryReportFlagsOwnerStep.DUTMemoryReportFlagsOwnerStep.flags_owned (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) entry.
Proof.
 move=> History.
 have [old [Root Width]]:=NutProof.DUTMemoryReportWidthOwnerHistory.DUTMemoryReportWidthOwnerHistory.history_width choices k previous entry History.
 have [flags [FlagRoot [Canonical Owned]]]:=DUTMemoryReportOwnerFlagsHistory.DUTMemoryReportOwnerFlagsHistory.history_flags choices k previous entry History.
 rewrite Root in FlagRoot. inversion FlagRoot; subst flags.
 have CarryWidth:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view (NutProof.DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.reg NutProof.DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width) (NutProof.DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.width NutProof.DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width) (NutProof.DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.clock NutProof.DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width)
 (NutProof.DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.decl_prefix NutProof.DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width) (NutProof.DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.decl_suffix NutProof.DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width) old Root (NutProof.DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.decl_split NutProof.DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width)
 (NutProof.DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.decl_after NutProof.DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width) (DUTMemoryReportWidthEdge.DUTMemoryReportWidthEdge.pending_frame NutProof.DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width).
 change (Store.acc (5%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc (5%num)(firrtl.LoCircuit.LoCircuit.next_registers old)) in CarryWidth.
 have CarryRead:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view (NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.reg NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.ReadFlag) (NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.width NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.ReadFlag) (NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.clock NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.ReadFlag)
 (NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.decl_prefix NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.ReadFlag) (NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.decl_suffix NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.ReadFlag) old Root (NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.decl_split NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.ReadFlag)
 (NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.decl_after NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.ReadFlag) (DUTMemoryReportFlagsCarry.DUTMemoryReportFlagsCarry.pending_frame NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.ReadFlag).
 change (Store.acc (13%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc (13%num)(firrtl.LoCircuit.LoCircuit.next_registers old)) in CarryRead.
 have CarryWrite:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view (NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.reg NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.WriteFlag) (NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.width NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.WriteFlag) (NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.clock NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.WriteFlag)
 (NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.decl_prefix NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.WriteFlag) (NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.decl_suffix NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.WriteFlag) old Root (NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.decl_split NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.WriteFlag)
 (NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.decl_after NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.WriteFlag) (DUTMemoryReportFlagsCarry.DUTMemoryReportFlagsCarry.pending_frame NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.WriteFlag).
 change (Store.acc (11%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc (11%num)(firrtl.LoCircuit.LoCircuit.next_registers old)) in CarryWrite.
 split.
 - rewrite CarryWidth. exact Width.
 - unfold NutProof.DUTMemoryReportFlagsOwnerStep.DUTMemoryReportFlagsOwnerStep.flags_owned. move=> Empty. rewrite CarryRead CarryWrite. exact (Owned Empty).
Qed.
Theorem accepted_has_owner q choices k p0 p1 older i0 s0 i1 s1 entry
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0) (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 NutProof.DUTMemoryReportWidthOwnerHistory.DUTMemoryReportWidthOwnerHistory.history choices k s0 entry ->
 is_zero(Store.acc (NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 exists id write source,entry=Some(id,(write,source)) /\
 Store.acc (5%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=NutProof.DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width write source.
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
