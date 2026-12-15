From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel FrontendBranchIndexTransport DUTFrontendPipelineWitness.
Module FrontendBranchIndexOwnerHistory.







(* Use the existing word/valid owner.  PC is a companion field, not a new
   existential source whose identity could differ from the word source. *)
Theorem history_pc choices k states entry : NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.history choices k states entry ->
 forall state,firrtl.LoCircuit.LoCircuit.state_at[::]states=Some state ->forall id capture,
 entry=Some(id,capture) ->
 Store.acc 46244%num(firrtl.LoCircuit.LoCircuit.current_values state)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 47219%num capture).
Proof.
 move=>History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate |
 k older i0 s0 i1 s1 entry v0 v1 History IH Evaluate];move=>state Root id capture At.
 - discriminate At.
 - have Same:state=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1.
   { have Other:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v1. rewrite Root in Other. exact(Some_inj Other). }
   subst state.
   have Next:=NutProof.FrontendBranchIndexTransport.FrontendBranchIndexTransport.actual_two_views choices _ _ _ _ _ _ _ v0 v1.
   unfold NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.advance in At.
   case Enabled:(is_zero(Store.acc 1343%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) && is_zero(Store.acc 47254%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)))in At;last discriminate At.
   case Capture:(is_zero(Store.acc 47215%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)))in At.
   + case Consume:(is_zero(Store.acc 47257%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)))in At;last discriminate At.
     have Before:=IH _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0) id capture At.
     by rewrite Next Capture Before NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
   + inversion At;subst id capture. by rewrite Next Capture.
Qed.
Theorem same_entry_decoder_pc choices k states entry previous inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)id capture:
 NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.history choices k states entry -> entry=Some(id,capture) ->
 Store.acc 3354%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 47219%num capture).
Proof.
 move=>History At.
 have PC:=history_pc choices k states entry History _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view) id capture At.
 by rewrite(NutProof.FrontendBranchIndexTransport.FrontendBranchIndexTransport.decoder_input_pc view)PC NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem same_entry_ibf_pc choices k states entry previous inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)id capture:
 NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.history choices k states entry ->entry=Some(id,capture) ->
 id<k /\ NutProof.DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices id capture /\
 Store.acc 3354%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 51296%num capture).
Proof.
 move=>History At.
 have[Earlier Event]:=NutProof.DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.origin_has_capture choices k states entry History id capture At.
 split;first exact Earlier. split;first exact Event.
 have PC:=same_entry_decoder_pc choices k states entry previous inputs view id capture History At.
 destruct Event as[older[oldinputs[oldstates[oldentry[oldview[OldHistory[Same Conditions]]]]]]].
 have Source:=NutProof.FrontendBranchIndexTransport.FrontendBranchIndexTransport.ibf_output_pc oldview. rewrite -Same in Source.
 by rewrite PC Source NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Print Assumptions history_pc.
Print Assumptions same_entry_decoder_pc.
Print Assumptions same_entry_ibf_pc.
End FrontendBranchIndexOwnerHistory.
