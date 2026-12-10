From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require EXMemoryReportJointFlags DUTMemoryReportFlagKindsStep.
Module EXMemoryReportJointKinds.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module F:=EXMemoryReportJointFlags.EXMemoryReportJointFlags.
Module K:=DUTMemoryReportFlagKindsStep.DUTMemoryReportFlagKindsStep.
Module B:=DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Theorem current_flag_kinds choices k states tokens stores entry :
 J.history choices k states tokens stores entry ->
 exists state,C.state_at [::] states=Some state /\ K.flag_kinds(C.current_values state)(J.owner_of entry).
Proof.
 intros History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores entry v0 v1 History IH Evaluate].
 - have First:=J.history_first choices initial_inputs initial k inputs states view Initialize Evaluate.
   have [state [Root [Bits Owned]]]:=F.current_flags_owned _ _ _ _ _ _ First.
   exists state. split;first exact Root. exact(Owned erefl).
 - destruct IH as [old [Root Kinds]].
   have [flags [FlagRoot [[r [w [Read Write]]] Owned]]]:=F.current_flags_owned _ _ _ _ _ _ History.
   rewrite Root in FlagRoot. inversion FlagRoot;subst flags.
   have Actual:=V.view_root v0. rewrite Root in Actual. inversion Actual;subst old.
   have Next:=K.next_flag_kinds v0 k(J.owner_of entry)r w Read Write Kinds.
   have CR:=F.carry v1 (V.view_state v0) B.ReadFlag(V.view_root v0).
   have CW:=F.carry v1 (V.view_state v0) B.WriteFlag(V.view_root v0).
   exists(V.view_state v1). split;first exact(V.view_root v1).
   rewrite J.owner_of_advance.
   unfold K.flag_kinds in Next|-*. rewrite CR CW. exact Next.
Qed.
Definition queue_write(q:Q.queue):bool := match q with Q.LoadQueue=>false|Q.StoreQueue=>true end.
Theorem accepted_capture_kind q choices k p0 p1 older i0 s0 i1 s1 tokens stores entry
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1) :
 J.history choices k s1 tokens stores entry ->
 is_zero(Store.acc(Q.enq_fire_wire q)(L.lane_store after))=false ->
 forall e,entry=Some e ->J.capture_write e=queue_write q.
Proof.
 intros History Enabled e At.
 have [state [Root Kinds]]:=current_flag_kinds _ _ _ _ _ _ History.
 have Actual:=V.view_root after. rewrite Root in Actual. inversion Actual;subst state.
 rewrite At in Kinds. cbn[J.owner_of K.flag_kinds] in Kinds.
 have [Response Flags]:=MemoryQueueAcceptedReportConditions.MemoryQueueAcceptedReportConditions.accepted_conditions q choices p0 p1 older i0 s0 i1 s1 before after Enabled.
 destruct q.
 - exact((proj1 Kinds)Flags).
 - exact((proj2 Kinds)(proj2 Flags)).
Qed.
Print Assumptions current_flag_kinds.
Print Assumptions accepted_capture_kind.
End EXMemoryReportJointKinds.
