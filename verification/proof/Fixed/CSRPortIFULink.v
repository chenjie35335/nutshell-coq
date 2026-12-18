From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From NutFixed Require Import CSRPortIFUPipeOrder.
Module CSRPortIFULink.
Import CSRPortIFUPipeOrder.CSRPortIFUPipeOrder.
Section Run.
Variable A:Type.
Fixpoint linked (start:A) (xs:seq (A*A)) (finish:A):Prop :=
 if xs is tok::rest then start=tok.1 /\ linked tok.2 rest finish else start=finish.
Lemma last start xs finish target:
 linked start xs finish ->
 linked start (xs++[::(finish,target)]) target.
Proof.
 elim:xs start=>[|[a b] xs IH] start;cbn [linked cat].
 - by move=> ->;split.
 move=> [H L]. exact (conj H (IH _ L)).
Qed.
Lemma keep start xs finish target (fire:bool):
 linked start xs finish ->
 linked start (xs++(if fire then [::(finish,target)] else [::])) (if fire then target else finish).
Proof.
 destruct fire;first exact (last _ _ _ _).
 by rewrite cats0.
Qed.
Theorem shift start xs finish target (pop fire:bool) current predicted:
 linked start xs finish ->
 (pop=true ->exists tail,xs=(current,predicted)::tail) ->
 linked (if pop then predicted else start)
 (tick _ xs pop fire (finish,target)) (if fire then target else finish).
Proof.
 move=> L Ready. unfold tick. apply keep. destruct pop;last exact L.
 have [tail Eq]:=Ready Logic.eq_refl. subst xs. exact (proj2 L).
Qed.
End Run.
Print Assumptions shift.
End CSRPortIFULink.
