From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Module LoadReportPipelineMath.
(* pending partial read, EX completion, and checker retirement are distinct phases. *)
Definition queued partial pending retiring := partial || pending || retiring.
Definition onehot partial pending retiring :=
 (partial && pending || partial && retiring || pending && retiring)=false.
Definition permitted partial pending flush response :=
 (response=true -> partial=false /\ pending=false) /\
 (flush=true -> response=false).
Definition next_partial flush response narrow := if flush then false else response && narrow.
Definition next_pending flush response narrow partial := if flush then false else partial || (response && ~~narrow).
Definition next_retiring flush pending := if flush then false else pending.
Definition consume retiring flush := retiring || flush.
Definition occupied filled response release := if release then filled && response else filled || response.
Lemma next_onehot partial pending retiring flush response narrow:
 onehot partial pending retiring ->permitted partial pending flush response ->
 onehot(next_partial flush response narrow)(next_pending flush response narrow partial)(next_retiring flush pending).
Proof.
 destruct partial,pending,retiring,flush,response,narrow;
 unfold onehot,permitted,next_partial,next_pending,next_retiring; simpl; intuition discriminate.
Qed.
Lemma tracks partial pending retiring flush response narrow:
 onehot partial pending retiring ->permitted partial pending flush response ->
 occupied(queued partial pending retiring)response(consume retiring flush)=
 queued(next_partial flush response narrow)(next_pending flush response narrow partial)(next_retiring flush pending).
Proof.
 destruct partial,pending,retiring,flush,response,narrow;
 unfold onehot,permitted,occupied,queued,consume,next_partial,next_pending,next_retiring; simpl; intuition discriminate.
Qed.
Lemma transfer partial pending retiring flush response:
 permitted partial pending flush response ->response=true ->
 queued partial pending retiring=consume retiring flush.
Proof.
 destruct partial,pending,retiring,flush,response;
 unfold permitted,queued,consume; simpl; intuition discriminate.
Qed.
Print Assumptions next_onehot.
Print Assumptions tracks.
Print Assumptions transfer.
End LoadReportPipelineMath.
