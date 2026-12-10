From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require DUTLSUWaitingReportHold DUTMemoryRequestPipelineControl EXMemoryRequestPipelineHistory.
Module EXMemoryPendingBusyPipelineStep.
Theorem busy_preserves_pending_query {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) k tokens entry query:
 is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 is_zero(Store.acc 3729%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry=(if is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then entry else None) /\
 EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens query=(if is_zero(Store.acc 3566%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))then None else query).
Proof.
 move=> Busy.
 have Request:=DUTLSUWaitingReportHold.DUTLSUWaitingReportHold.waiting_no_request view Busy.
 have Query:is_zero(Store.acc 3729%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { case Capture:(is_zero(Store.acc 3729%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
   have Active:=DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.query_capture_has_cpu_request view Capture.
   rewrite Request in Active. discriminate Active. }
 have Metadata:=DUTLSUWaitingReportHold.DUTLSUWaitingReportHold.waiting_capture_hold view k tokens entry Busy.
 split;first exact Request. split;first exact Query. split;first exact Metadata.
 unfold EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query.
 rewrite Query. reflexivity.
Qed.
Print Assumptions busy_preserves_pending_query.
End EXMemoryPendingBusyPipelineStep.
