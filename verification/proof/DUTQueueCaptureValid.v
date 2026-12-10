From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTQueueFrontendCapture DUTQueueNoSecondCapture.
Module DUTQueueCaptureValid.
Theorem capture_valid choices id second store :
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices id second store ->
 Store.acc (2223%num) store=[::true].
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
 exact (proj2 Valid).
Qed.
Print Assumptions capture_valid.
End DUTQueueCaptureValid.
