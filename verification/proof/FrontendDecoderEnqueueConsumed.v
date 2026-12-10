From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require FrontendDecoderSourceLedger FrontendCFQueueHandshake DUTFrontendPipelineFields.
Module FrontendDecoderEnqueueConsumed.
Module L:=FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.
Module P:=L.P. Module A:=L.A. Module V:=L.V.
Module Q:=QueuePacketWriteSemantics.QueuePacketWriteSemantics.
Module B:=DUTFrontendPipelineFields.DUTFrontendPipelineFields.
Module C:=LoCircuit.LoCircuit.
Lemma selected_reset_enqueue position te store:
 Q.select position te store=Q.Input0 ->
 is_zero(Store.acc 2%num store)=true /\ is_zero(Store.acc 2225%num store)=false.
Proof.
 unfold Q.select.
 case Reset:(is_zero(Store.acc 2%num store));last discriminate.
 case Enqueue:(is_zero(Store.acc 2225%num store));first discriminate.
 move=>_. by split.
Qed.
Theorem actual_gates choices initial whole current entry last origins items sources position:
 L.flow choices initial whole current entry last origins items sources ->
 Q.select position(V.view_types(P.actual choices current))(A.lane_store(P.actual choices current))=Q.Input0 ->
 is_zero(Store.acc 1343%num(A.lane_store(P.actual choices current)))=true /\
 is_zero(Store.acc 47257%num(A.lane_store(P.actual choices current)))=false.
Proof.
 move=>Flow Selected.
 have[Reset Enqueue]:=selected_reset_enqueue _ _ _ Selected.
 have[_ Decoder]:=L.histories _ _ _ _ _ _ _ _ _ Flow.
 have Facts:=L.D.pointer_facts _ _ _ _ _ _ Decoder.
 have Fire:=FrontendCFQueueHandshake.FrontendCFQueueHandshake.actual_fire_equals_enqueue(P.actual choices current)Facts.
 have ResetValue:=A.lane_reference_connection(P.actual choices current)1343%num 2%num 1
   ltac:(apply B.statement_pending;cbn[B.statements List.In];tauto)
   ltac:(apply B.field_type;cbn[B.typed_fields List.In];tauto).
 split;last by rewrite Fire.
 rewrite ResetValue ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(is_zero_zeros Reset)low_zeros.
 exact(zeros_is_zero 1).
Qed.
Theorem actual_consumed_if_clear choices initial whole current entry last origins items sources position:
 L.flow choices initial whole current entry last origins items sources ->
 Q.select position(V.view_types(P.actual choices current))(A.lane_store(P.actual choices current))=Q.Input0 ->
 is_zero(Store.acc 47254%num(A.lane_store(P.actual choices current)))=true ->
 L.F.consumed(A.lane_store(P.actual choices current))entry=entry.
Proof.
 move=>Flow Selected Clear.
 have[Reset Fire]:=actual_gates _ _ _ _ _ _ _ _ _ position Flow Selected.
 by rewrite /L.F.consumed Reset Fire Clear.
Qed.
(* Physical packet writes also occur on flush edges. Those writes do not
   survive the actual logical FIFO cancellation, so keep that branch. *)
Theorem actual_consumed_or_flush choices initial whole current entry last origins items sources position:
 L.flow choices initial whole current entry last origins items sources ->
 Q.select position(V.view_types(P.actual choices current))(A.lane_store(P.actual choices current))=Q.Input0 ->
 (is_zero(Store.acc 47254%num(A.lane_store(P.actual choices current)))=true /\
  L.F.consumed(A.lane_store(P.actual choices current))entry=entry) \/
 (is_zero(Store.acc 47254%num(A.lane_store(P.actual choices current)))=false /\
  L.F.consumed(A.lane_store(P.actual choices current))entry=None).
Proof.
 move=>Flow Selected. have[Reset Fire]:=actual_gates _ _ _ _ _ _ _ _ _ position Flow Selected.
 unfold L.F.consumed. rewrite Reset Fire.
 case Flush:(is_zero(Store.acc 47254%num(A.lane_store(P.actual choices current)))).
 - left. by split.
 - right. by split.
Qed.
Print Assumptions actual_consumed_or_flush.
End FrontendDecoderEnqueueConsumed.
