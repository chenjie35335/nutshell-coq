From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From NutFixed Require Import LoadReportPipelineMath.
Module LoadReportPipelineTrace.
Record phase:=Phase {part:bool;pend:bool;retire:bool}.
Record event:=Event {response:bool;narrow:bool;flush:bool}.
Definition queued p:=LoadReportPipelineMath.LoadReportPipelineMath.queued(part p)(pend p)(retire p).
Definition onehot p:=LoadReportPipelineMath.LoadReportPipelineMath.onehot(part p)(pend p)(retire p).
Definition permitted p e:=LoadReportPipelineMath.LoadReportPipelineMath.permitted(part p)(pend p)(flush e)(response e).
Definition next p e:=Phase
 (LoadReportPipelineMath.LoadReportPipelineMath.next_partial(flush e)(response e)(narrow e))
 (LoadReportPipelineMath.LoadReportPipelineMath.next_pending(flush e)(response e)(narrow e)(part p))
 (LoadReportPipelineMath.LoadReportPipelineMath.next_retiring(flush e)(pend p)).
Definition release p e:=LoadReportPipelineMath.LoadReportPipelineMath.consume(retire p)(flush e).
Definition queue_next q p e:=LoadReportPipelineMath.LoadReportPipelineMath.occupied q(response e)(release p e).
Inductive runs:phase ->bool ->seq event ->phase ->bool ->Prop:=
 | Done p q:runs p q [::]p q
 | More p q e es final value:permitted p e ->
   runs(next p e)(queue_next q p e)es final value ->runs p q(e::es)final value.
Lemma preserves p q es final value:runs p q es final value ->
 onehot p ->q=queued p ->onehot final /\ value=queued final.
Proof.
 move=> Run. induction Run as[p q|p q e es final value Allow Tail IH]; move=> One Track.
 - exact(conj One Track).
 - have NextOne:onehot(next p e).
   { exact(LoadReportPipelineMath.LoadReportPipelineMath.next_onehot _ _ _ _ _ _ One Allow). }
   have NextTrack:queue_next q p e=queued(next p e).
   { rewrite Track. exact(LoadReportPipelineMath.LoadReportPipelineMath.tracks _ _ _ _ _ _ One Allow). }
   exact(IH NextOne NextTrack).
Qed.
Theorem initialized_credit es final value e:
 runs(Phase false false false)false es final value ->permitted final e ->response e=true ->
 value=release final e.
Proof.
 move=> Run Allow Live.
 have[_ Track]:=preserves _ _ _ _ _ Run Logic.eq_refl Logic.eq_refl.
 rewrite Track. exact(LoadReportPipelineMath.LoadReportPipelineMath.transfer _ _ _ _ _ Allow Live).
Qed.
Print Assumptions preserves.
Print Assumptions initialized_credit.
End LoadReportPipelineTrace.
