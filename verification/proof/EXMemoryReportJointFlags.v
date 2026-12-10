From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import EXMemoryReportJointHistory DUTMemoryReportFlagsOwnerStep DUTMemoryReportInitial DUTMemoryReportFlagsCarry MemoryQueueAcceptedReportConditions.
Module EXMemoryReportJointFlags.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module G:=DUTMemoryReportFlagsOwnerStep.DUTMemoryReportFlagsOwnerStep.
Module O:=DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.
Module B:=DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module FC:=DUTMemoryReportFlagsCarry.DUTMemoryReportFlagsCarry.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Local Opaque NutCoreModel.lo_module_0_stmts C.pending C.reg_ids C.type_env.
Lemma carry {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states) old l :
 C.state_at [::] previous=Some old ->
 Store.acc(B.reg l)(L.lane_store view)=Store.acc(B.reg l)(C.next_registers old).
Proof.
 intros Root. exact(L.lane_current_carry view (B.reg l)(B.width l)(B.clock l)
 (B.decl_prefix l)(B.decl_suffix l)old Root(B.decl_split l)(B.decl_after l)(FC.pending_frame l)).
Qed.
Theorem current_flags_owned choices k states tokens stores entry :
 J.history choices k states tokens stores entry ->
 exists state,C.state_at [::] states=Some state /\
 (exists r w,Store.acc 13%num(C.current_values state)=[::r] /\ Store.acc 11%num(C.current_values state)=[::w]) /\
 G.flags_owned(C.current_values state)(J.owner_of entry).
Proof.
 intros History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores entry v0 v1 History IH Evaluate].
 - have [old [Root Flags]]:=DUTMemoryReportInitial.DUTMemoryReportInitial.initial_flags choices initial_inputs initial Initialize.
   have CR:=carry view old B.ReadFlag Root. have CW:=carry view old B.WriteFlag Root.
   have Read:Store.acc 13%num(L.lane_store view)=[::false] by rewrite CR (Flags B.ReadFlag).
   have Write:Store.acc 11%num(L.lane_store view)=[::false] by rewrite CW (Flags B.WriteFlag).
   exists(V.view_state view). split;first exact(V.view_root view). split.
   + exists false,false. exact(conj Read Write).
   + unfold G.flags_owned. intros Empty. exact(conj Read Write).
 - destruct IH as [old [Root [[r [w [Read Write]]] Owned]]].
   have Actual:=V.view_root v0. rewrite Root in Actual. inversion Actual;subst old.
   have NextOwned:=G.next_flags_owned v0 k (J.owner_of entry) r w Read Write Owned.
   have CR:=carry v1 (V.view_state v0) B.ReadFlag (V.view_root v0).
   have CW:=carry v1 (V.view_state v0) B.WriteFlag (V.view_root v0).
   have [nr Nr]:=FC.current_bit choices _ _ _ _ _ _ _ v0 v1 B.ReadFlag.
   have [nw Nw]:=FC.current_bit choices _ _ _ _ _ _ _ v0 v1 B.WriteFlag.
   exists(V.view_state v1). split;first exact(V.view_root v1). split.
   + exists nr,nw. exact(conj Nr Nw).
   + rewrite J.owner_of_advance. unfold G.flags_owned. intros Empty.
     rewrite CR CW. exact(NextOwned Empty).
Qed.
Theorem accepted_has_joint_capture q choices k p0 p1 older i0 s0 i1 s1 tokens stores entry
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1) :
 J.history choices k s1 tokens stores entry ->
 is_zero(Store.acc(Q.enq_fire_wire q)(L.lane_store after))=false ->
 exists e,entry=Some e /\
 Store.acc 5%num(L.lane_store after)=O.captured_width(J.capture_write e)(J.capture_store e).
Proof.
 intros History Enabled.
 have [state [Root Width]]:=J.current_width_owner _ _ _ _ _ _ History.
 have [flag_state [FlagRoot [Bits Owned]]]:=current_flags_owned _ _ _ _ _ _ History.
 rewrite Root in FlagRoot. inversion FlagRoot;subst flag_state.
 have Actual:=V.view_root after. rewrite Root in Actual. inversion Actual;subst state.
 destruct entry as [e|].
 - exists e. split;first reflexivity. exact(Width(J.capture_cycle e)(J.capture_write e)(J.capture_store e)erefl).
 - have [NoRead NoWrite]:=Owned erefl.
   have [Response Flags]:=MemoryQueueAcceptedReportConditions.MemoryQueueAcceptedReportConditions.accepted_conditions q choices p0 p1 older i0 s0 i1 s1 before after Enabled.
   destruct q.
   + rewrite NoRead in Flags. discriminate Flags.
   + have Bad:=proj2 Flags. rewrite NoWrite in Bad. discriminate Bad.
Qed.
Print Assumptions current_flags_owned.
Print Assumptions accepted_has_joint_capture.
End EXMemoryReportJointFlags.
