From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone ValueFlowCertificates.
From NutUpdated Require Import TLBExecution DUTFrontendPipelineBindings DUTFrontendPipelineFields DUTFrontendPipelineControl DUTFrontendPipelineControlView DUTFrontendPipelineInitial DUTFrontendPipelineBits DUTFrontendPipelineStep DUTFrontendPipelineHistory.
Module DUTFrontendPipelineWitness.
Definition capture_event choices id store : Prop :=
 exists older inputs states entry
 (view:ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle id) older inputs states),
 DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.history choices id states entry /\ store=ActualRegisterLane.lane_store view /\
 is_zero (Store.acc (1343%num) store)=true /\
 is_zero (Store.acc (82704%num) store)=true /\
 is_zero (Store.acc (82665%num) store)=false.
Theorem origin_has_capture choices k states entry :
 DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.history choices k states entry ->
 forall id store,entry=Some(id,store) -> id < k /\ capture_event choices id store.
Proof.
 move=> History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate |
 k older i0 s0 i1 s1 entry v0 v1 History IH Evaluate]; move=> id store At.
 - discriminate At.
 - unfold DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.advance in At.
   case Enable:(is_zero(Store.acc (1343%num)(ActualRegisterLane.lane_store v0)) && is_zero(Store.acc (82704%num)(ActualRegisterLane.lane_store v0))) in At; last discriminate At.
   case Capture:(is_zero(Store.acc (82665%num)(ActualRegisterLane.lane_store v0))) in At.
   + case Consume:(is_zero(Store.acc (82707%num)(ActualRegisterLane.lane_store v0))) in At; last discriminate At.
     have [Earlier Event]:=IH id store At.
     split; [exact (ltn_trans Earlier (ltnSn k))|exact Event].
   + inversion At; subst id store. split; first exact (ltnSn k).
     move/andP:Enable=>[Reset Flush].
     exists older,i0,s0,entry,v0. split; first exact History. split; first reflexivity.
     exact (conj Reset (conj Flush Capture)).
Qed.
Theorem capture_input_valid choices id store : capture_event choices id store ->
 Store.acc (81429%num) store=[::true] /\ is_zero (Store.acc (1343%num) store)=true.
Proof.
 move=> [older [inputs [states [entry [view [History [Same [Reset [Flush Capture]]]]]]]]].
 subst store.
 have [Old _]:=DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.history_correspondence choices id states entry History (ActualFlatEdgeView.view_state view) (ActualFlatEdgeView.view_root view).
 have [iv [ready [consume [flush [reset [Frontier ResetWord]]]]]]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.actual_frontier view (DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.occupied entry) Old.
 have Grab:=DUTFrontendPipelineControl.DUTFrontendPipelineControl.control_value choices (LoFormalExpr.LoFormalExpr.Cycle id) [::] _ _ (DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.occupied entry) iv ready consume flush (82665%num) (Fuint 1) [::iv && ready]
 Frontier (DUTFrontendPipelineControlView.DUTFrontendPipelineControlView.actual_equations _ _ _ _ _ view) ltac:(cbn [DUTFrontendPipelineControl.DUTFrontendPipelineControl.targets List.In];tauto).
 have Input:=DUTFrontendPipelineStep.DUTFrontendPipelineStep.field_fact _ _ _ (81429%num) (Fuint 1) [::iv] Frontier ltac:(cbn [DUTFrontendPipelineControl.DUTFrontendPipelineControl.frontier List.In];tauto).
 rewrite (proj2 Grab) in Capture.
 destruct iv,ready; try discriminate Capture. split; [exact (proj2 Input)|exact Reset].
Qed.
Print Assumptions origin_has_capture.
Print Assumptions capture_input_valid.
End DUTFrontendPipelineWitness.
