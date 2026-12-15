From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import DUTMemoryReportCurrentOwner DUTMemoryReportFlags DUTMemoryReportQueueView MemoryQueueInitial MemoryQueueControlBindings MemoryQueueStateCarry.
Module MemoryQueueFirstNoEnqueue.









Theorem first_enqueue_false q choices reset_sample initial phase inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states) :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0] (0%num) [::] [::] reset_sample true=Some initial ->
 Store.acc (NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Initialize.
 have History:=NutProof.DUTMemoryReportWidthOwnerHistory.DUTMemoryReportWidthOwnerHistory.history_initial choices reset_sample initial Initialize.
 have [_ Owned]:=DUTMemoryReportCurrentOwner.DUTMemoryReportCurrentOwner.current_owner_facts choices 0 initial None phase inputs states view History.
 have [NoRead NoWrite]:=Owned erefl.
 have [_ [_ [_ [_ [ReportR ReportW]]]]]:=DUTMemoryReportFlags.DUTMemoryReportFlags.flag_and_report_nodes choices phase initial inputs states view false false NoRead NoWrite.
 cbn zeta in ReportR,ReportW. rewrite !andbF in ReportR,ReportW.
 have [Load Store]:=DUTMemoryReportQueueView.DUTMemoryReportQueueView.actual_report_to_queue choices phase initial inputs states view false false ReportR ReportW.
 have Input:Store.acc (NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by destruct q.
 have [old [Root Zero]]:=MemoryQueueInitial.MemoryQueueInitial.initial_controls choices reset_sample initial Initialize.
 have Ve:=MemoryQueueInitial.MemoryQueueInitial.initial_current_zero choices phase initial inputs states view old (NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.enq_lane q) Root Zero.
 have Vd:=MemoryQueueInitial.MemoryQueueInitial.initial_current_zero choices phase initial inputs states view old (NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.deq_lane q) Root Zero.
 have Vf:=MemoryQueueInitial.MemoryQueueInitial.initial_current_zero choices phase initial inputs states view old (NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.full_lane q) Root Zero.
 have [ready Ready]:=NutProof.MemoryQueueStateCarry.MemoryQueueStateCarry.connection_bit view (NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.output_ready q)(NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.ready_source q)
 ltac:(destruct q;cbn [NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.output_ready NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.ready_source NutProof.MemoryQueueControlBindings.MemoryQueueControlBindings.statements List.In];tauto)
 ltac:(destruct q;cbn [NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.output_ready NutProof.MemoryQueueControlBindings.MemoryQueueControlBindings.wires List.In];tauto).
 have [_ [_ [_ [Fire Rest]]]]:=NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.combinational q choices phase initial inputs states view false false false false ready Ve Vd Vf Input Ready.
 exact Fire.
Qed.
Print Assumptions first_enqueue_false.
End MemoryQueueFirstNoEnqueue.
