From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTQueuePacketOriginHistory DUTQueueSelectionWritten.
Module DUTQueueOriginWrittenFlag.
Definition written origin := match origin with DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.Cleared=>false | DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket _ _ _=>true end.
Lemma advance_flag k te store origins position :
 written (DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance k te store origins position)=
 QueuePacketSelectionWritten.QueuePacketSelectionWritten.flag (written (origins position)) (QueuePacketWriteSemantics.QueuePacketWriteSemantics.select position te store).
Proof.
 unfold DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance. destruct (QueuePacketWriteSemantics.QueuePacketWriteSemantics.select position te store); reflexivity.
Qed.
Theorem control_advance k te store origins head tail v0 v1 r0 r1 flush position :
 head < 4 -> position < 4 ->
 DUTQueuePointerStep.DUTQueuePointerStep.control_view te store head tail v0 v1 r0 r1 flush ->
 written (DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance k te store origins position)=
 QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.written_next (~~is_zero (Store.acc (2%num) store)) head
 (QueueRingActualControlAlgebra.QueueRingActualControlAlgebra.enqueue head tail v0 v1) (fun p=>written (origins p)) position.
Proof.
 move=> Head Position Controls. rewrite advance_flag.
 exact (DUTQueueSelectionWritten.DUTQueueSelectionWritten.control_selection te store head tail v0 v1 r0 r1 flush
 (written (origins position)) position Head Position Controls).
Qed.
Print Assumptions advance_flag.
Print Assumptions control_advance.
End DUTQueueOriginWrittenFlag.
