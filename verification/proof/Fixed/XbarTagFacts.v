From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From nbits Require Import NBits.
From NutFixed Require Import XbarTags.
Module XbarTagFacts.
Lemma selected c response a b :
 is_zero [::response && XbarTags.XbarTags.matches c a b]=false ->
 [::a;b]=XbarTags.XbarTags.word c /\ response=true.
Proof. destruct c,response,a,b; vm_compute; intros H; try discriminate; auto. Qed.
End XbarTagFacts.
