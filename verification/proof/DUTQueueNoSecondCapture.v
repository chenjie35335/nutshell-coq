From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import QueueControlNoSecondInput DUTFrontendSecondLaneDisabled DUTQueuePointerCanonicalStep DUTQueueOriginWrittenHistory DUTQueuePacketOriginWitness.
Module DUTQueueNoSecondCapture.
Theorem history_view_never_input1 choices k previous inputs states origins
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) previous inputs states) :
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices k states origins ->
 forall position,QueuePacketWriteSemantics.QueuePacketWriteSemantics.select position (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) <> QueuePacketWriteSemantics.QueuePacketWriteSemantics.Input1.
Proof.
 move=> History.
 have [state [Root [Pointers Invariant]]]:=DUTQueueOriginWrittenHistory.DUTQueueOriginWrittenHistory.history_written _ _ _ _ History.
 have Equal : state=ActualFlatEdgeView.ActualFlatEdgeView.view_state view.
 { rewrite (ActualFlatEdgeView.ActualFlatEdgeView.view_root view) in Root. inversion Root. reflexivity. }
 subst state.
 have [v0 [v1 [r0 [r1 [flush Controls]]]]]:=DUTQueuePointerCanonicalStep.DUTQueuePointerCanonicalStep.actual_control _ _ _ _ _ view Pointers.
 exact (QueueControlNoSecondInput.QueueControlNoSecondInput.control_select_never_input1
 _ _ _ _ v0 v1 r0 r1 flush Controls
 (DUTFrontendSecondLaneDisabled.DUTFrontendSecondLaneDisabled.actual_output_valid_zero view)).
Qed.
Theorem capture_is_first choices id second store :
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices id second store -> second=false.
Proof.
 move=> [older [inputs [states [origins [view [History [Same [position [Bound Selected]]]]]]]]].
 destruct second; last reflexivity.
 have Impossible:=history_view_never_input1 choices id older inputs states origins view History position.
 exfalso. exact (Impossible Selected).
Qed.
Theorem input_origin_is_first choices k states origins :
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices k states origins ->
 forall position id second store,position < 4 -> origins position=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket id second store -> second=false.
Proof.
 move=> History position id second store Bound Source.
 have [_ Capture]:=DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.input_origin_has_actual_capture choices k states origins History position id second store Bound Source.
 exact (capture_is_first _ _ _ _ Capture).
Qed.
Print Assumptions history_view_never_input1.
Print Assumptions capture_is_first.
Print Assumptions input_origin_is_first.
End DUTQueueNoSecondCapture.
