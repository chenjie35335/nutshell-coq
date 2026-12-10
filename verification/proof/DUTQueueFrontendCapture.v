From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTFrontendPipelineWitness DUTFrontendPipelineInputRoute DUTQueueNoSecondCapture.
Module DUTQueueFrontendCapture.
Lemma input0_selected slot te store :
 QueuePacketWriteSemantics.QueuePacketWriteSemantics.select slot te store=QueuePacketWriteSemantics.QueuePacketWriteSemantics.Input0 ->
 is_zero (Store.acc (3334%num) store)=false.
Proof.
 unfold QueuePacketWriteSemantics.QueuePacketWriteSemantics.select.
 repeat match goal with |-context[if ?b then _ else _]=>case: b end;
 intros At; try discriminate At; reflexivity.
Qed.
Theorem queue_capture_frontend choices id second store :
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices id second store ->
 exists frontend_id frontend_store,
 frontend_id < id /\
 DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices frontend_id frontend_store /\
 Store.acc (3388%num) store=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (47213%num) frontend_store).
Proof.
 move=> Capture.
 have First:=DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.capture_is_first _ _ _ _ Capture.
 subst second.
 destruct Capture as [older [inputs [states [origins [view [History [Same [position [Bound Selected]]]]]]]]].
 subst store.
 have Selected0:=input0_selected _ _ _ Selected.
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
 rewrite (DUTFrontendPipelineInputRoute.DUTFrontendPipelineInputRoute.input_word view) (Word _ _ erefl) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 reflexivity.
Qed.
Print Assumptions input0_selected.
Print Assumptions queue_capture_frontend.
End DUTQueueFrontendCapture.
