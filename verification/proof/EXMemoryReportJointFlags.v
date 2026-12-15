From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import EXMemoryReportJointHistory DUTMemoryReportFlagsOwnerStep DUTMemoryReportInitial DUTMemoryReportFlagsCarry MemoryQueueAcceptedReportConditions.
Module EXMemoryReportJointFlags.









Local Opaque NutCoreModel.lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Lemma carry {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) old l :
 firrtl.LoCircuit.LoCircuit.state_at [::] previous=Some old ->
 Store.acc(NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.reg l)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc(NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.reg l)(firrtl.LoCircuit.LoCircuit.next_registers old).
Proof.
 intros Root. exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view (NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.reg l)(NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.width l)(NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.clock l)
 (NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.decl_prefix l)(NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.decl_suffix l)old Root(NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.decl_split l)(NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.decl_after l)(NutProof.DUTMemoryReportFlagsCarry.DUTMemoryReportFlagsCarry.pending_frame l)).
Qed.
Theorem current_flags_owned choices k states tokens stores entry :
 NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.history choices k states tokens stores entry ->
 exists state,firrtl.LoCircuit.LoCircuit.state_at [::] states=Some state /\
 (exists r w,Store.acc 13%num(firrtl.LoCircuit.LoCircuit.current_values state)=[::r] /\ Store.acc 11%num(firrtl.LoCircuit.LoCircuit.current_values state)=[::w]) /\
 NutProof.DUTMemoryReportFlagsOwnerStep.DUTMemoryReportFlagsOwnerStep.flags_owned(firrtl.LoCircuit.LoCircuit.current_values state)(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.owner_of entry).
Proof.
 intros History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores entry v0 v1 History IH Evaluate].
 - have [old [Root Flags]]:=DUTMemoryReportInitial.DUTMemoryReportInitial.initial_flags choices initial_inputs initial Initialize.
   have CR:=carry view old NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.ReadFlag Root. have CW:=carry view old NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.WriteFlag Root.
   have Read:Store.acc 13%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite CR (Flags NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.ReadFlag).
   have Write:Store.acc 11%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite CW (Flags NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.WriteFlag).
   exists(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split;first exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view). split.
   + exists false,false. exact(conj Read Write).
   + unfold NutProof.DUTMemoryReportFlagsOwnerStep.DUTMemoryReportFlagsOwnerStep.flags_owned. intros Empty. exact(conj Read Write).
 - destruct IH as [old [Root [[r [w [Read Write]]] Owned]]].
   have Actual:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0. rewrite Root in Actual. inversion Actual;subst old.
   have NextOwned:=NutProof.DUTMemoryReportFlagsOwnerStep.DUTMemoryReportFlagsOwnerStep.next_flags_owned v0 k (NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.owner_of entry) r w Read Write Owned.
   have CR:=carry v1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0) NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.ReadFlag (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0).
   have CW:=carry v1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0) NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.WriteFlag (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0).
   have [nr Nr]:=NutProof.DUTMemoryReportFlagsCarry.DUTMemoryReportFlagsCarry.current_bit choices _ _ _ _ _ _ _ v0 v1 NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.ReadFlag.
   have [nw Nw]:=NutProof.DUTMemoryReportFlagsCarry.DUTMemoryReportFlagsCarry.current_bit choices _ _ _ _ _ _ _ v0 v1 NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.WriteFlag.
   exists(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1). split;first exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v1). split.
   + exists nr,nw. exact(conj Nr Nw).
   + rewrite NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.owner_of_advance. unfold NutProof.DUTMemoryReportFlagsOwnerStep.DUTMemoryReportFlagsOwnerStep.flags_owned. intros Empty.
     rewrite CR CW. exact(NextOwned Empty).
Qed.
Theorem accepted_has_joint_capture q choices k p0 p1 older i0 s0 i1 s1 tokens stores entry
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.history choices k s1 tokens stores entry ->
 is_zero(Store.acc(NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 exists e,entry=Some e /\
 Store.acc 5%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=NutProof.DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e)(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e).
Proof.
 intros History Enabled.
 have [state [Root Width]]:=NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.current_width_owner _ _ _ _ _ _ History.
 have [flag_state [FlagRoot [Bits Owned]]]:=current_flags_owned _ _ _ _ _ _ History.
 rewrite Root in FlagRoot. inversion FlagRoot;subst flag_state.
 have Actual:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root after. rewrite Root in Actual. inversion Actual;subst state.
 destruct entry as [e|].
 - exists e. split;first reflexivity. exact(Width(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle e)(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e)(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e)erefl).
 - have [NoRead NoWrite]:=Owned erefl.
   have [Response Flags]:=MemoryQueueAcceptedReportConditions.MemoryQueueAcceptedReportConditions.accepted_conditions q choices p0 p1 older i0 s0 i1 s1 before after Enabled.
   destruct q.
   + rewrite NoRead in Flags. discriminate Flags.
   + have Bad:=proj2 Flags. rewrite NoWrite in Bad. discriminate Bad.
Qed.
Print Assumptions current_flags_owned.
Print Assumptions accepted_has_joint_capture.
End EXMemoryReportJointFlags.
