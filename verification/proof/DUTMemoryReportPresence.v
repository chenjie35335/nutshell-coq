From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTMemoryReportQueueEvent DUTLSUResponseRoute.
Module DUTMemoryReportPresence.
Definition selected_queue (s:Store.t) :=
 if is_zero(Store.acc 13%num s) then MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue
 else MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue.
Section Actual.
Context {choices p0 p1 older i0 s0 i1 s1}
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1).
Theorem report_input_present :
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 (is_zero(Store.acc 13%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false \/
 is_zero(Store.acc 11%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false) ->
 Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid
 (selected_queue(ActualRegisterLane.ActualRegisterLane.lane_store after)))
 (ActualRegisterLane.ActualRegisterLane.lane_store after)=[::true].
Proof.
 intros Backend Presence.
 have Response:Store.acc 1808%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store after).
 { rewrite(DUTLSUResponseRoute.DUTLSUResponseRoute.report_fire_is_inner_response after).
   exact(DUTLSUResponseRoute.DUTLSUResponseRoute.inner_valid_is_backend_valid after). }
 have[r[w Flags]]:=DUTMemoryReportFlagsEdge.DUTMemoryReportFlagsEdge.successful_flag_edge choices p0 p1 older i0 s0 i1 s1 before after.
 cbn zeta in Flags. destruct Flags as[Read[Write[NR[NW[ReportR ReportW]]]]].
 have[Load Store]:=DUTMemoryReportQueueView.DUTMemoryReportQueueView.actual_report_to_queue choices p1 s0 i1 s1 after _ _ ReportR ReportW.
 change(Store.acc 9294%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::negb(is_zero(Store.acc 1808%num(ActualRegisterLane.ActualRegisterLane.lane_store after)))&&r])in Load.
 change(Store.acc 9211%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::negb(is_zero(Store.acc 1808%num(ActualRegisterLane.ActualRegisterLane.lane_store after)))&&negb r&&w])in Store.
 rewrite Response Backend in Load Store.
 change(Store.acc 13%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::r])in Read.
 change(Store.acc 11%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::w])in Write.
 rewrite Read Write in Presence. unfold selected_queue. rewrite Read.
 destruct r,w;cbn in Presence |- *;try(destruct Presence as[Bad|Bad];discriminate Bad).
 - exact Load.
 - exact Load.
 - exact Store.
Qed.
Theorem present_input_full_gate :
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 (is_zero(Store.acc 13%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false \/
 is_zero(Store.acc 11%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false) ->
 exists e d f,
 let q:=selected_queue(ActualRegisterLane.ActualRegisterLane.lane_store after) in
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_reg q)(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::e] /\
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.deq_reg q)(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::d] /\
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.full_reg q)(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::f] /\
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store after)=
 [::negb(MemoryQueueOccupancy.MemoryQueueOccupancy.full e d f)].
Proof.
 intros Backend Flags.
 have Present:=report_input_present Backend Flags.
 set q:=selected_queue(ActualRegisterLane.ActualRegisterLane.lane_store after) in Present |- *.
 have[e[d[f[r[w Facts]]]]]:=DUTMemoryReportQueueEvent.DUTMemoryReportQueueEvent.actual_accepted_report q choices p0 p1 older i0 s0 i1 s1 before after.
 cbn zeta in Facts. destruct Facts as[Read[Write[Enq[Deq[Full[Input Fire]]]]]].
 change(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid q)(ActualRegisterLane.ActualRegisterLane.lane_store after)=
 [::DUTMemoryReportQueueEvent.DUTMemoryReportQueueEvent.reported q(negb(is_zero(Store.acc 1808%num(ActualRegisterLane.ActualRegisterLane.lane_store after))))r w])in Input.
 have Selected:DUTMemoryReportQueueEvent.DUTMemoryReportQueueEvent.reported q(negb(is_zero(Store.acc 1808%num(ActualRegisterLane.ActualRegisterLane.lane_store after))))r w=true.
 { have Same:=Logic.eq_trans(Logic.eq_sym Input)Present. injection Same. exact(fun Equal=>Equal). }
 exists e,d,f. cbn zeta. split;first exact Enq. split;first exact Deq. split;first exact Full.
 change(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store after)=
 [::negb(MemoryQueueOccupancy.MemoryQueueOccupancy.full e d f)&&DUTMemoryReportQueueEvent.DUTMemoryReportQueueEvent.reported q(negb(is_zero(Store.acc 1808%num(ActualRegisterLane.ActualRegisterLane.lane_store after))))r w])in Fire.
 by rewrite Selected andbT in Fire.
Qed.
End Actual.
Print Assumptions report_input_present.
Print Assumptions present_input_full_gate.
End DUTMemoryReportPresence.
