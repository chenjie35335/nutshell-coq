From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel FrontendBranchIndexTransport DUTFrontendPipelineWitness.
Module FrontendBranchIndexOwnerHistory.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module H:=DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.
Module W:=DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.
Module T:=FrontendBranchIndexTransport.FrontendBranchIndexTransport.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
(* Use the existing word/valid owner.  PC is a companion field, not a new
   existential source whose identity could differ from the word source. *)
Theorem history_pc choices k states entry : H.history choices k states entry ->
 forall state,C.state_at[::]states=Some state ->forall id capture,
 entry=Some(id,capture) ->
 Store.acc 46244%num(C.current_values state)=C.fit(Fuint 4)(Store.acc 47219%num capture).
Proof.
 move=>History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate |
 k older i0 s0 i1 s1 entry v0 v1 History IH Evaluate];move=>state Root id capture At.
 - discriminate At.
 - have Same:state=V.view_state v1.
   { have Other:=V.view_root v1. rewrite Root in Other. exact(Some_inj Other). }
   subst state.
   have Next:=T.actual_two_views choices _ _ _ _ _ _ _ v0 v1.
   unfold H.advance in At.
   case Enabled:(is_zero(Store.acc 1343%num(L.lane_store v0)) && is_zero(Store.acc 47254%num(L.lane_store v0)))in At;last discriminate At.
   case Capture:(is_zero(Store.acc 47215%num(L.lane_store v0)))in At.
   + case Consume:(is_zero(Store.acc 47257%num(L.lane_store v0)))in At;last discriminate At.
     have Before:=IH _ (V.view_root v0) id capture At.
     by rewrite Next Capture Before P.fit_idempotent.
   + inversion At;subst id capture. by rewrite Next Capture.
Qed.
Theorem same_entry_decoder_pc choices k states entry previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)id capture:
 H.history choices k states entry -> entry=Some(id,capture) ->
 Store.acc 3354%num(L.lane_store view)=C.fit(Fuint 4)(Store.acc 47219%num capture).
Proof.
 move=>History At.
 have PC:=history_pc choices k states entry History _ (V.view_root view) id capture At.
 by rewrite(T.decoder_input_pc view)PC P.fit_idempotent.
Qed.
Theorem same_entry_ibf_pc choices k states entry previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)id capture:
 H.history choices k states entry ->entry=Some(id,capture) ->
 id<k /\ W.capture_event choices id capture /\
 Store.acc 3354%num(L.lane_store view)=C.fit(Fuint 4)(Store.acc 51296%num capture).
Proof.
 move=>History At.
 have[Earlier Event]:=W.origin_has_capture choices k states entry History id capture At.
 split;first exact Earlier. split;first exact Event.
 have PC:=same_entry_decoder_pc choices k states entry previous inputs view id capture History At.
 destruct Event as[older[oldinputs[oldstates[oldentry[oldview[OldHistory[Same Conditions]]]]]]].
 have Source:=T.ibf_output_pc oldview. rewrite -Same in Source.
 by rewrite PC Source P.fit_idempotent.
Qed.
Print Assumptions history_pc.
Print Assumptions same_entry_decoder_pc.
Print Assumptions same_entry_ibf_pc.
End FrontendBranchIndexOwnerHistory.
