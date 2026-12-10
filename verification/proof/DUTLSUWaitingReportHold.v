From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTLSURequestIdleState DUTMemoryReportRequestOwner EXMemoryRequestPipelineTrace EXMemoryReportJointExecution EXMemoryRequestPipelineExecution DUTMemoryReachedView DUTLSULegalInputRun DUTLSURequestOwner DUTMemoryLegalRequestOrigin EXTokenHistoryValidity EXFunctionPacketOrigin EXFunctionHistoryRaw EXMemoryReportJointWitness.
Module DUTLSUWaitingReportHold.
Theorem waiting_no_request {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=> NonIdle. case Request:(is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
 have Idle:=DUTLSURequestIdleState.DUTLSURequestIdleState.request_requires_idle_state view Request.
 rewrite Idle in NonIdle. discriminate NonIdle.
Qed.
Theorem waiting_capture_hold {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)k tokens entry :
 is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry=
 if is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then entry else None.
Proof.
 move=> NonIdle. have Request:=waiting_no_request view NonIdle.
 have NoCapture:(negb(is_zero(Store.acc 1835%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) ||negb(is_zero(Store.acc 1852%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))=false.
 { case Capture:(negb(is_zero(Store.acc 1835%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) ||negb(is_zero(Store.acc 1852%num(ActualRegisterLane.ActualRegisterLane.lane_store view))));last reflexivity.
   have Active:=DUTMemoryReportRequestOwner.DUTMemoryReportRequestOwner.capture_has_request view Capture.
   rewrite Request in Active. discriminate Active. }
 unfold EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance.
 case Reset:(is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 case Read:(is_zero(Store.acc 1835%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in NoCapture |- *;
 case Write:(is_zero(Store.acc 1852%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in NoCapture |- *;try reflexivity;discriminate NoCapture.
Qed.
Print Assumptions waiting_no_request.
Print Assumptions waiting_capture_hold.
End DUTLSUWaitingReportHold.
