From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel FrontendPCOwnerHistory DUTQueueFrontendCapture RecordedIssuePCImmediatePacket IssuePacketPCOwnerChain PCPipelineObservation.
Module FrontendPCIssueOwnerChain.






Theorem queue_capture_same_frontend choices id second store :
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices id second store ->
 exists frontend_id frontend_store,
 frontend_id < id /\
 DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices frontend_id frontend_store /\
 Store.acc (3388%num) store=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (47213%num) frontend_store) /\
 Store.acc (3387%num) store=LoCircuit.LoCircuit.fit (Fuint 39) (Store.acc (51299%num) frontend_store).
Proof.
 move=> Capture.
 have First:=DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.capture_is_first _ _ _ _ Capture.
 subst second.
 destruct Capture as [older [inputs [states [origins [view [History [Same [position [Bound Selected]]]]]]]]].
 subst store.
 have Selected0:=DUTQueueFrontendCapture.DUTQueueFrontendCapture.input0_selected _ _ _ Selected.
 have [state [Root [Pointers Invariant]]]:=DUTQueueOriginWrittenHistory.DUTQueueOriginWrittenHistory.history_written _ _ _ _ History.
 have Equal : state=ActualFlatEdgeView.ActualFlatEdgeView.view_state view.
 { rewrite (ActualFlatEdgeView.ActualFlatEdgeView.view_root view) in Root. inversion Root. reflexivity. }
 subst state.
 have [v0 [v1 [r0 [r1 [flush [Input [Output Rest]]]]]]]:=DUTQueuePointerCanonicalStep.DUTQueuePointerCanonicalStep.actual_control _ _ _ _ _ view Pointers.
 have Arb:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ (3334%num) (Fuint 1) [::v0] Output ltac:(cbn [DUTQueueEnqueueControl.DUTQueueEnqueueControl.targets List.In];tauto).
 have Valid:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ (2223%num) (Fuint 1) [::v0] Input ltac:(cbn [DUTQueueEnqueueControl.DUTQueueEnqueueControl.frontier List.In];tauto).
 rewrite (proj2 Arb) in Selected0. destruct v0; last discriminate Selected0.
 have [entry Pipeline]:=DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.queue_history_pipeline _ _ _ _ History.
 have [Occupied Word]:=DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.history_correspondence _ _ _ _ Pipeline _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Route:=DUTFrontendPipelineInputRoute.DUTFrontendPipelineInputRoute.input_valid view.
 rewrite Occupied (proj2 Valid) in Route.
 destruct entry as [[frontend_id frontend_store]|]; last discriminate Route.
 have [Earlier Event]:=DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.origin_has_capture _ _ _ _ Pipeline _ _ erefl.
 exists frontend_id,frontend_store. split; first exact Earlier. split; first exact Event.
 split.
 - rewrite (DUTFrontendPipelineInputRoute.DUTFrontendPipelineInputRoute.input_word view) (Word _ _ erefl) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
 - exact(proj2(proj2(FrontendPCOwnerHistory.FrontendPCOwnerHistory.same_entry_ibf_pc
   choices id states (Some(frontend_id,frontend_store)) older inputs view frontend_id frontend_store Pipeline erefl))).
Qed.
(* This relation records actual capture times and one shared frontend source for
   the decoder word and PC.  It is produced from histories, never assumed as an
   environment condition. *)
Definition packet_origin choices owner frontend_id frontend_store : Prop :=
 exists enqueue source,
 frontend_id<enqueue /\ enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices frontend_id frontend_store /\
 Store.acc 3388%num source=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 47213%num frontend_store) /\
 Store.acc 3387%num source=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num frontend_store).
Theorem recorded_issue_frontend_pc choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)owner issue:
 stores owner=Some issue ->
 exists frontend_id frontend_store,
 packet_origin choices owner frontend_id frontend_store /\
 Store.acc 8141%num issue=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num frontend_store).
Proof.
 move=>At.
 have[enqueue[source[Earlier[Event[PC Rest]]]]]:=
 RecordedIssuePCImmediatePacket.RecordedIssuePCImmediatePacket.recorded_packet_payload_function_fu
 choices k states tokens stores History owner issue At.
 have[frontend_id[frontend_store[FrontEarlier[Capture[Word SourcePC]]]]]:=
 queue_capture_same_frontend choices enqueue false source Event.
 exists frontend_id,frontend_store. split.
 - exists enqueue,source. exact(conj FrontEarlier(conj Earlier(conj Event(conj Capture(conj Word SourcePC))))).
 - by rewrite PC SourcePC ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem same_owner_ex_frontend_pc choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)owner issue:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->stores owner=Some issue ->
 exists frontend_id frontend_store,
 packet_origin choices owner frontend_id frontend_store /\
 Store.acc 8141%num issue=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num frontend_store) /\
 Store.acc 7676%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num frontend_store).
Proof.
 move=>History Slot At.
 have[frontend_id[frontend_store[Origin PC]]]:=recorded_issue_frontend_pc choices k states tokens stores History owner issue At.
 exists frontend_id,frontend_store. split;first exact Origin. split;first exact PC.
 by rewrite(IssuePacketPCOwnerChain.IssuePacketPCOwnerChain.same_owner_ex_pc
 choices k states tokens stores previous inputs view owner issue History Slot At)PC ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
(* Payload transport under the real EX-consume control.  This does not assert
   that a canceled token retires, or that the reference architectural PC equals
   this payload.  The live owner is the existing EX ledger slot. *)
Theorem same_owner_checker_frontend_pc choices k states tokens stores older i0 i1 s1 i2 s2
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 states)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states i1 s1)
 (v2:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)s1 i2 s2)owner issue:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->stores owner=Some issue ->
 is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=false ->
 exists frontend_id frontend_store,
 packet_origin choices owner frontend_id frontend_store /\
 Store.acc 8601%num(ActualRegisterLane.ActualRegisterLane.lane_store v2)=CommitPCContract.CommitPCContract.pc_sign_extension39
 (LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num frontend_store)).
Proof.
 move=>History Slot At Consume.
 have[frontend_id[frontend_store[Origin[IssuePC EXPC]]]]:=
 same_owner_ex_frontend_pc choices k states tokens stores older i0 v0 owner issue History Slot At.
 exists frontend_id,frontend_store. split;first exact Origin.
 by rewrite(PCPipelineObservation.PCPipelineObservation.ex_pc_to_checker_three_views
 choices _ _ _ _ _ _ _ _ _ _ v0 v1 v2 Consume)EXPC ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Print Assumptions queue_capture_same_frontend.
Print Assumptions recorded_issue_frontend_pc.
Print Assumptions same_owner_ex_frontend_pc.
Print Assumptions same_owner_checker_frontend_pc.
End FrontendPCIssueOwnerChain.
