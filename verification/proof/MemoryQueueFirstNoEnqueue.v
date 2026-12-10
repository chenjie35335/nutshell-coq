From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import DUTMemoryReportCurrentOwner DUTMemoryReportFlags DUTMemoryReportQueueView MemoryQueueInitial MemoryQueueControlBindings MemoryQueueStateCarry.
Module MemoryQueueFirstNoEnqueue.
Module C:=LoCircuit.LoCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module H:=DUTMemoryReportWidthOwnerHistory.DUTMemoryReportWidthOwnerHistory.
Module B:=MemoryQueueControlBindings.MemoryQueueControlBindings.
Module S:=MemoryQueueStateCarry.MemoryQueueStateCarry.
Theorem first_enqueue_false q choices reset_sample initial phase inputs states
 (view:V.edge_view choices phase initial inputs states) :
 R.eval_module choices F.Initial 1 [::NutCoreModel.lo_module_0] (0%num) [::] [::] reset_sample true=Some initial ->
 Store.acc (Q.enq_fire_wire q)(L.lane_store view)=[::false].
Proof.
 move=> Initialize.
 have History:=H.history_initial choices reset_sample initial Initialize.
 have [_ Owned]:=DUTMemoryReportCurrentOwner.DUTMemoryReportCurrentOwner.current_owner_facts choices 0 initial None phase inputs states view History.
 have [NoRead NoWrite]:=Owned erefl.
 have [_ [_ [_ [_ [ReportR ReportW]]]]]:=DUTMemoryReportFlags.DUTMemoryReportFlags.flag_and_report_nodes choices phase initial inputs states view false false NoRead NoWrite.
 cbn zeta in ReportR,ReportW. rewrite !andbF in ReportR,ReportW.
 have [Load Store]:=DUTMemoryReportQueueView.DUTMemoryReportQueueView.actual_report_to_queue choices phase initial inputs states view false false ReportR ReportW.
 have Input:Store.acc (Q.input_valid q)(L.lane_store view)=[::false] by destruct q.
 have [old [Root Zero]]:=MemoryQueueInitial.MemoryQueueInitial.initial_controls choices reset_sample initial Initialize.
 have Ve:=MemoryQueueInitial.MemoryQueueInitial.initial_current_zero choices phase initial inputs states view old (Q.enq_lane q) Root Zero.
 have Vd:=MemoryQueueInitial.MemoryQueueInitial.initial_current_zero choices phase initial inputs states view old (Q.deq_lane q) Root Zero.
 have Vf:=MemoryQueueInitial.MemoryQueueInitial.initial_current_zero choices phase initial inputs states view old (Q.full_lane q) Root Zero.
 have [ready Ready]:=S.connection_bit view (Q.output_ready q)(Q.ready_source q)
 ltac:(destruct q;cbn [Q.output_ready Q.ready_source B.statements List.In];tauto)
 ltac:(destruct q;cbn [Q.output_ready B.wires List.In];tauto).
 have [_ [_ [_ [Fire Rest]]]]:=Q.combinational q choices phase initial inputs states view false false false false ready Ve Vd Vf Input Ready.
 exact Fire.
Qed.
Print Assumptions first_enqueue_false.
End MemoryQueueFirstNoEnqueue.
