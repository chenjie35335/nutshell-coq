From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTFrontendPipelineWitness DUTFrontendAssumeResetControlView.
Module DUTFrontendCaptureAssumeGate.
Theorem actual_capture_gate choices id store :
 DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices id store ->
 Store.acc (46226%num) store=[::true] /\ Store.acc (46225%num) store=[::true].
Proof.
 move=> Event. have [Valid ResetOff]:=DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_input_valid _ _ _ Event.
 split; first exact Valid.
 destruct Event as [older [inputs [states [entry [view [History [Same [Reset [Flush Capture]]]]]]]]].
 subst store.
 have [Old _]:=DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.history_correspondence _ _ _ _ History _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have [iv [ready [consume [flush [reset [Frontier ResetWord]]]]]]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.actual_frontier view _ Old.
 rewrite ResetWord in ResetOff. destruct reset; first discriminate ResetOff.
 have Typ:=DUTFrontendPipelineFields.DUTFrontendPipelineFields.field_type view (1343%num) (Fuint 1) ltac:(cbn [DUTFrontendPipelineFields.DUTFrontendPipelineFields.typed_fields List.In];tauto).
 have ResetFrontier : ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (DUTFrontendAssumeResetControl.DUTFrontendAssumeResetControl.frontier false).
 { constructor; [exact (conj Typ ResetWord)|constructor]. }
 have Fact:=DUTFrontendAssumeResetControl.DUTFrontendAssumeResetControl.control_value choices (LoFormalExpr.LoFormalExpr.Cycle id) [::] _ _ false (46225%num) (Fuint 1) [::true] ResetFrontier (DUTFrontendAssumeResetControlView.DUTFrontendAssumeResetControlView.actual_equations _ _ _ _ _ view) ltac:(cbn [DUTFrontendAssumeResetControl.DUTFrontendAssumeResetControl.targets List.In];tauto).
 exact (proj2 Fact).
Qed.
Print Assumptions actual_capture_gate.
End DUTFrontendCaptureAssumeGate.
