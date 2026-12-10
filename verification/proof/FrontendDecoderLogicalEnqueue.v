From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require FrontendDecoderEnqueueConsumed DUTQueueSinglePacketAdvance DecoderRedirectCancelStep FetchRedirectCancellation.
Module FrontendDecoderLogicalEnqueue.
Module K:=FrontendDecoderEnqueueConsumed.FrontendDecoderEnqueueConsumed.
Module L:=FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.
Module P:=L.P. Module A:=L.A. Module V:=L.V.
Module O:=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.
Module Q:=QueuePacketWriteSemantics.QueuePacketWriteSemantics.
Module Ring:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.
Theorem actual_flush_equal {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc 1876%num(A.lane_store view)=Store.acc 47254%num(A.lane_store view).
Proof.
 rewrite(DecoderRedirectCancelStep.DecoderRedirectCancelStep.actual_decoder_flush view).
 exact(Logic.eq_sym(proj1(proj2(FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes view)))).
Qed.
Lemma control_enqueue_selected te store head tail valid r0 r1 flush:
 head<4 ->
 DUTQueuePointerCanonicalStep.DUTQueuePointerCanonicalStep.control_view te store head tail valid false r0 r1 flush ->
 is_zero(Store.acc 2%num store)=true ->Ring.allow head tail&&valid=true ->
 Q.select head te store=Q.Input0.
Proof.
 move=>Bound Control Reset Enqueue.
 have At:=DUTQueueSinglePacketAdvance.DUTQueueSinglePacketAdvance.control_slot
  0 te store(fun _=>O.Cleared)head tail valid r0 r1 flush head Bound Bound Control.
 unfold QueueSinglePacketFIFO.QueueSinglePacketFIFO.update in At.
 rewrite Reset Enqueue eqxx /= in At.
 unfold O.advance in At.
 case Selected:(Q.select head te store)in At;try discriminate At.
 exact Selected.
Qed.
(* The guard is the actual logical enqueue branch of FIFO mutation.
   Its reset/flush alternatives cancel the queue rather than restricting runs. *)
Theorem actual_logical_consume choices initial whole current entry last origins items sources valid r0 r1 flush:
 L.flow choices initial whole current entry last origins items sources ->
 DUTQueuePointerCanonicalStep.DUTQueuePointerCanonicalStep.control_view
  (V.view_types(P.actual choices current))(A.lane_store(P.actual choices current))
  (L.D.head choices current)(L.D.tail choices current)valid false r0 r1 flush ->
 is_zero(Store.acc 2%num(A.lane_store(P.actual choices current)))=true ->
 Ring.allow(L.D.head choices current)(L.D.tail choices current)&&valid=true ->
 is_zero(Store.acc 1876%num(A.lane_store(P.actual choices current)))=true ->
 L.F.consumed(A.lane_store(P.actual choices current))entry=entry.
Proof.
 move=>Flow Control Reset Enqueue Clear.
 have[_ Decoder]:=L.histories _ _ _ _ _ _ _ _ _ Flow.
 have Facts:=L.D.pointer_facts _ _ _ _ _ _ Decoder.
 have[Bound _]:=DUTQueuePointerFacts.DUTQueuePointerFacts.head_index _ Facts.
 have Selected:=control_enqueue_selected _ _ _ _ _ _ _ _ Bound Control Reset Enqueue.
 have FrontClear:is_zero(Store.acc 47254%num(A.lane_store(P.actual choices current)))=true.
 { rewrite -(actual_flush_equal(P.actual choices current)). exact Clear. }
 exact(K.actual_consumed_if_clear _ _ _ _ _ _ _ _ _ (L.D.head choices current)Flow Selected FrontClear).
Qed.
Print Assumptions actual_logical_consume.
End FrontendDecoderLogicalEnqueue.
