From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTLSURequestOwner DUTLSURequestProperties DUTMemoryReportRequestOwner EXMemoryAcceptedFIFOConsumption EXMemoryReportQueueWitness.
Module MemoryReceiptActualRequestAlignment.







Ltac member:=apply DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.member_pending;cbn[DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.statements List.In];tauto.
Ltac wiretype:=apply DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.wire_type;cbn[DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.wires List.In];tauto.
Ltac nodetype:=apply DUTLSURequestOwnerTypes.DUTLSURequestOwnerTypes.node_type;cbn[DUTLSURequestOwnerTypes.DUTLSURequestOwnerTypes.targets List.In];tauto.
Theorem actual_request_has_inner_valid {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 44959%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Request.
 case Valid:(is_zero(Store.acc 44959%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44959%num 44958%num 1 ltac:(member)ltac:(wiretype).
 have Width:size(Store.acc 44959%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Zero:=@is_zero_zeros _ Valid. rewrite Width in Zero.
 have First:=DUTLSURequestOwner.DUTLSURequestOwner.and_false view 45430%num 44959%num 45431%num ltac:(cbn[DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.statements List.In];tauto)ltac:(wiretype)ltac:(nodetype)Zero.
 have Second:=DUTLSURequestOwner.DUTLSURequestOwner.and_false view 45428%num 45430%num 45429%num ltac:(cbn[DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.statements List.In];tauto)ltac:(nodetype)ltac:(nodetype)First.
 have Last:=DUTLSURequestOwner.DUTLSURequestOwner.and_false view 45255%num 45428%num 45427%num ltac:(cbn[DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.statements List.In];tauto)ltac:(nodetype)ltac:(nodetype)Second.
 rewrite(DUTMemoryRequestRouting.DUTMemoryRequestRouting.request_105_source view)Last in Request. discriminate Request.
Qed.
Definition captured_alignment(e:EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture):Prop:=
 is_zero(Store.acc 105%num(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e))=false /\
 is_zero(Store.acc 44959%num(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e))=false /\
 Store.acc 44972%num(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e)=[::false] /\Store.acc 44971%num(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e)=[::false].
Theorem witnessed_actual_request_alignment choices stores captured:
 EXMemoryReportJointWitness.EXMemoryReportJointWitness.witnessed choices stores captured ->captured_alignment captured.
Proof.
 move=>[older[inputs[states[tokens[origin[view[History[Same[Token[Maps Gate]]]]]]]]]].
 have Capture:(~~is_zero(Store.acc 1835%num(ActualRegisterLane.ActualRegisterLane.lane_store view))||~~is_zero(Store.acc 1852%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=true.
 { rewrite -Same. destruct Gate as[Reset[[ReadKind Read]|[WriteKind[Read Write]]]].
   - by rewrite Read.
   - by rewrite Write orbT. }
 have Request:=DUTMemoryReportRequestOwner.DUTMemoryReportRequestOwner.capture_has_request view Capture.
 have Valid:=actual_request_has_inner_valid view Request.
 have[ReadAligned WriteAligned]:=DUTLSURequestProperties.DUTLSURequestProperties.request_implies_aligned view Request.
 unfold captured_alignment. rewrite Same.
 exact(conj Request(conj Valid(conj ReadAligned WriteAligned))).
Qed.
Theorem accepted_actual_receipt_request_alignment q choices initial whole k older inputs states view tokens stores entry labels cache query output captured:
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole k older inputs states view tokens stores entry labels cache query output ->
 List.In(Some captured)labels ->captured_alignment captured.
Proof.
 move=>Actual Member.
 have Queue:=EXMemoryAcceptedFIFOConsumption.EXMemoryAcceptedFIFOConsumption.same_execution_queue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Actual.
 have[Age Witness]:=EXMemoryReportQueueWitness.EXMemoryReportQueueWitness.actual_capture_member q choices k states tokens stores entry labels captured Queue Member.
 exact(witnessed_actual_request_alignment choices stores captured Witness).
Qed.
End MemoryReceiptActualRequestAlignment.
Print Assumptions MemoryReceiptActualRequestAlignment.actual_request_has_inner_valid.
Print Assumptions MemoryReceiptActualRequestAlignment.accepted_actual_receipt_request_alignment.
