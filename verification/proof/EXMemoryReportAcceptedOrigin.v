From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryReportJointFlags EXMemoryReportLegalCapture MemoryQueueAcceptedRetainedWidth.
Module EXMemoryReportAcceptedOrigin.
Theorem accepted_labelled_payload q choices k p0 p1 older i0 previous i1 states tokens stores entry
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 previous)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 previous i1 states) :
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.history choices k states tokens stores entry ->
 is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)
 (ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 exists e,entry=Some e /\
 MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.payload
 (MemoryQueueAcceptedReportedWidth.MemoryQueueAcceptedReportedWidth.width_field q)
 (ActualRegisterLane.ActualRegisterLane.lane_store after)=
 DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width
 (EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e)
 (EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e).
Proof.
 move=> History Enabled.
 have [e [At Width]]:=EXMemoryReportJointFlags.EXMemoryReportJointFlags.accepted_has_joint_capture
 q choices k p0 p1 older i0 previous i1 states tokens stores entry before after History Enabled.
 exists e. split;first exact At.
 rewrite (MemoryQueueAcceptedRetainedWidth.MemoryQueueAcceptedRetainedWidth.accepted_retained_payload q choices p0 p1 older i0 previous i1 states before after Enabled) Width.
 unfold DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width.
 exact (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _).
Qed.
Theorem execute_accepted_legal_payload q choices inputs initial sample samples future final p0 p1 older i0 previous i1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 previous)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 previous i1 final) :
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] 0%num(sample::samples)initial=Some final ->
 is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)
 (ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 exists k tokens stores e,
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.history choices k final tokens stores(Some e) /\
 EXMemoryReportLegalCapture.EXMemoryReportLegalCapture.legal_payload stores e /\
 MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.payload
 (MemoryQueueAcceptedReportedWidth.MemoryQueueAcceptedReportedWidth.width_field q)
 (ActualRegisterLane.ActualRegisterLane.lane_store after)=
 DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width
 (EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e)
 (EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e).
Proof.
 move=> Whole Initialize Along Run Enabled.
 have [k [tokens [stores [entry [History Legal]]]]]:=
 EXMemoryReportLegalCapture.EXMemoryReportLegalCapture.execute_legal_captures
 choices inputs initial sample samples future final Whole Initialize Along Run.
 have [e [At Width]]:=accepted_labelled_payload q choices k p0 p1 older i0 previous i1 final tokens stores entry before after History Enabled.
 exists k,tokens,stores,e. split;first by rewrite -At.
 split;[exact(Legal e At)|exact Width].
Qed.
Print Assumptions accepted_labelled_payload.
Print Assumptions execute_accepted_legal_payload.
End EXMemoryReportAcceptedOrigin.
