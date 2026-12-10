From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require EXMemoryReportJointKinds DUTMemoryReportPresence.
Module DUTMemoryFunctionSelectedKindFlags.
Theorem selected_queue_matches_capture q choices k states tokens stores entry phase previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)e:
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.history choices k states tokens stores entry ->
 entry=Some e ->
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e=EXMemoryReportJointKinds.EXMemoryReportJointKinds.queue_write q ->
 (is_zero(Store.acc 13%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false \/
 is_zero(Store.acc 11%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false) ->
 DUTMemoryReportPresence.DUTMemoryReportPresence.selected_queue(ActualRegisterLane.ActualRegisterLane.lane_store view)=q.
Proof.
 intros History At Kind Presence.
 have[state[Root Kinds]]:=EXMemoryReportJointKinds.EXMemoryReportJointKinds.current_flag_kinds _ _ _ _ _ _ History.
 have Actual:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite Root in Actual. inversion Actual;subst state.
 rewrite At in Kinds. cbn[EXMemoryReportJointHistory.EXMemoryReportJointHistory.owner_of DUTMemoryReportFlagKindsStep.DUTMemoryReportFlagKindsStep.flag_kinds]in Kinds.
 destruct Kinds as[ReadKind WriteKind].
 unfold DUTMemoryReportPresence.DUTMemoryReportPresence.selected_queue.
 destruct q.
 - change(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e=false)in Kind.
   case Read:(is_zero(Store.acc 13%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
   destruct Presence as[ReadActive|WriteActive].
   + rewrite Read in ReadActive. discriminate ReadActive.
   + have Wrong:=WriteKind WriteActive. rewrite Kind in Wrong. discriminate Wrong.
 - change(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e=true)in Kind.
   case Read:(is_zero(Store.acc 13%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
   have Wrong:=ReadKind Read. rewrite Kind in Wrong. discriminate Wrong.
Qed.
Theorem target_report_input_valid q choices k p0 p1 older i0 s0 i1 s1 tokens stores entry
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)e:
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.history choices k s1 tokens stores entry ->
 entry=Some e ->
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e=EXMemoryReportJointKinds.EXMemoryReportJointKinds.queue_write q ->
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 (is_zero(Store.acc 13%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false \/
 is_zero(Store.acc 11%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false) ->
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid q)(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::true].
Proof.
 intros History At Kind Backend Presence.
 have Selected:=selected_queue_matches_capture q choices k s1 tokens stores entry p1 s0 i1 after e History At Kind Presence.
 have Present:=DUTMemoryReportPresence.DUTMemoryReportPresence.report_input_present before after Backend Presence.
 by rewrite Selected in Present.
Qed.
Theorem target_report_full_gate q choices k p0 p1 older i0 s0 i1 s1 tokens stores entry
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)e:
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.history choices k s1 tokens stores entry ->
 entry=Some e ->
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e=EXMemoryReportJointKinds.EXMemoryReportJointKinds.queue_write q ->
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 (is_zero(Store.acc 13%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false \/
 is_zero(Store.acc 11%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false) ->
 exists enq deq full,
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_reg q)(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::enq] /\
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.deq_reg q)(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::deq] /\
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.full_reg q)(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::full] /\
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store after)=
 [::negb(MemoryQueueOccupancy.MemoryQueueOccupancy.full enq deq full)].
Proof.
 intros History At Kind Backend Presence.
 have Selected:=selected_queue_matches_capture q choices k s1 tokens stores entry p1 s0 i1 after e History At Kind Presence.
 destruct(DUTMemoryReportPresence.DUTMemoryReportPresence.present_input_full_gate before after Backend Presence) as[enq[deq[full Gate]]].
 cbn zeta in Gate. rewrite Selected in Gate.
 exists enq,deq,full. exact Gate.
Qed.
Print Assumptions selected_queue_matches_capture.
Print Assumptions target_report_input_valid.
Print Assumptions target_report_full_gate.
End DUTMemoryFunctionSelectedKindFlags.
