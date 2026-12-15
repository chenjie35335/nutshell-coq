From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ActualFlatEdgeView DUTMemoryReportFlagsEdge DUTMemoryReportQueueView
 MemoryQueueControlEdge MemoryQueueOccupancy MemoryQueueStateCarry MemoryQueueControlBindings.
Module DUTMemoryReportQueueEvent.


Definition reported q response r w := match q with
 | MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue=>response && r
 | MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue=>response && negb r && w end.
Theorem actual_accepted_report q choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0) (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 exists e d f r w,
 let s:=firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after) in
 let response:=negb (is_zero (Store.acc (1808%num) s)) in
 Store.acc (13%num) s=[::r] /\ Store.acc (11%num) s=[::w] /\
 Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.enq_reg q) s=[::e] /\
 Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.deq_reg q) s=[::d] /\
 Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.full_reg q) s=[::f] /\
 Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid q) s=[::reported q response r w] /\
 Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q) s=
 [::negb (MemoryQueueOccupancy.MemoryQueueOccupancy.full e d f) && reported q response r w].
Proof.
 have [r [w Flags]] := DUTMemoryReportFlagsEdge.DUTMemoryReportFlagsEdge.successful_flag_edge choices p0 p1 older i0 s0 i1 s1 before after.
 cbn zeta in Flags. destruct Flags as [Vr [Vw [Nr [Nw [ReportR ReportW]]]]].
 have [Load Store] := DUTMemoryReportQueueView.DUTMemoryReportQueueView.actual_report_to_queue choices p1 s0 i1 s1 after _ _ ReportR ReportW.
 have Input : Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid q) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=
 [::reported q (negb (is_zero (Store.acc (1808%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))))) r w].
 { destruct q; assumption. }
 have [e [d [f [iv [ready Control]]]]] := MemoryQueueControlEdge.MemoryQueueControlEdge.successful_control_edge q choices p0 p1 older i0 s0 i1 s1 before after.
 cbn zeta in Control. destruct Control as [Ve [Vd [Vf [FE [FD Rest]]]]].
 have [rd Ready] := MemoryQueueStateCarry.MemoryQueueStateCarry.connection_bit after
 (MemoryQueueControlEdge.MemoryQueueControlEdge.output_ready q)
 (MemoryQueueControlEdge.MemoryQueueControlEdge.ready_source q)
 ltac:(destruct q; cbn [MemoryQueueControlEdge.MemoryQueueControlEdge.output_ready MemoryQueueControlEdge.MemoryQueueControlEdge.ready_source MemoryQueueControlBindings.MemoryQueueControlBindings.statements List.In]; tauto)
 ltac:(destruct q; cbn [MemoryQueueControlEdge.MemoryQueueControlEdge.output_ready MemoryQueueControlBindings.MemoryQueueControlBindings.wires List.In]; tauto).
 have [Te [Td [Tf [Fire Others]]]] := MemoryQueueControlEdge.MemoryQueueControlEdge.combinational q choices p1 s0 i1 s1 after e d f _ rd Ve Vd Vf Input Ready.
 exists e,d,f,r,w. cbn zeta. repeat split; assumption.
Qed.
Print Assumptions actual_accepted_report.
End DUTMemoryReportQueueEvent.
