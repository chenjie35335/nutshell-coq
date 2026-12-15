From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require EXMemoryReportJointFlags DUTMemoryReportFlagKindsStep.
Module EXMemoryReportJointKinds.
Theorem current_flag_kinds choices k states tokens stores entry :
 NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.history choices k states tokens stores entry ->
 exists state,firrtl.LoCircuit.LoCircuit.state_at [::] states=Some state /\ NutProof.DUTMemoryReportFlagKindsStep.DUTMemoryReportFlagKindsStep.flag_kinds(firrtl.LoCircuit.LoCircuit.current_values state)(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.owner_of entry).
Proof.
 intros History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores entry v0 v1 History IH Evaluate].
 - have First:=NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.history_first choices initial_inputs initial k inputs states view Initialize Evaluate.
   have [state [Root [Bits Owned]]]:=NutProof.EXMemoryReportJointFlags.EXMemoryReportJointFlags.current_flags_owned _ _ _ _ _ _ First.
   exists state. split;first exact Root. exact(Owned erefl).
 - destruct IH as [old [Root Kinds]].
   have [flags [FlagRoot [[r [w [Read Write]]] Owned]]]:=NutProof.EXMemoryReportJointFlags.EXMemoryReportJointFlags.current_flags_owned _ _ _ _ _ _ History.
   rewrite Root in FlagRoot. inversion FlagRoot;subst flags.
   have Actual:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0. rewrite Root in Actual. inversion Actual;subst old.
   have Next:=NutProof.DUTMemoryReportFlagKindsStep.DUTMemoryReportFlagKindsStep.next_flag_kinds v0 k(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.owner_of entry)r w Read Write Kinds.
   have CR:=NutProof.EXMemoryReportJointFlags.EXMemoryReportJointFlags.carry v1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0) NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.ReadFlag(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0).
   have CW:=NutProof.EXMemoryReportJointFlags.EXMemoryReportJointFlags.carry v1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0) NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.WriteFlag(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0).
   exists(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1). split;first exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v1).
   rewrite NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.owner_of_advance.
   unfold NutProof.DUTMemoryReportFlagKindsStep.DUTMemoryReportFlagKindsStep.flag_kinds in Next|-*. rewrite CR CW. exact Next.
Qed.
Definition queue_write(q:NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.queue):bool := match q with NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue=>false|NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue=>true end.
Theorem accepted_capture_kind q choices k p0 p1 older i0 s0 i1 s1 tokens stores entry
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.history choices k s1 tokens stores entry ->
 is_zero(Store.acc(NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 forall e,entry=Some e ->NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e=queue_write q.
Proof.
 intros History Enabled e At.
 have [state [Root Kinds]]:=current_flag_kinds _ _ _ _ _ _ History.
 have Actual:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root after. rewrite Root in Actual. inversion Actual;subst state.
 rewrite At in Kinds. cbn[NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.owner_of NutProof.DUTMemoryReportFlagKindsStep.DUTMemoryReportFlagKindsStep.flag_kinds] in Kinds.
 have [Response Flags]:=MemoryQueueAcceptedReportConditions.MemoryQueueAcceptedReportConditions.accepted_conditions q choices p0 p1 older i0 s0 i1 s1 before after Enabled.
 destruct q.
 - exact((proj1 Kinds)Flags).
 - exact((proj2 Kinds)(proj2 Flags)).
Qed.
Print Assumptions current_flag_kinds.
Print Assumptions accepted_capture_kind.
End EXMemoryReportJointKinds.
