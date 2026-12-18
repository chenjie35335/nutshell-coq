From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutFixed Require Import RFPortJointDivCount.
Module RFJointDivLedger.
Import RFJointDivCount.
Definition held (s:Store.t):=is_zero (Store.acc 8924%num s)=true.
Definition controls (c:bool) (s:Store.t):=
 Store.acc 79742%num s=[::false] /\ Store.acc 79747%num s=[::~~c] /\
 Store.acc 79753%num s=[::c] /\ Store.acc 79738%num s=[::false].
Definition launch s:=Store.acc 79738%num s=[::true] /\ held s.
Definition progress s:=Store.acc 79738%num s=[::false] /\ held s.
Definition amount x y:=Store.acc 79712%num y=low 6 (Store.acc 79745%num x).
Inductive timeline (a b c:Store.t) (tail:seq Store.t):Z -> Store.t -> seq Store.t -> Prop:=
 | begin_step y :
 launch a -> progress b -> held c -> controls false c -> amount b c ->
 size (Store.acc 79712%num c) = 6 ->
 timeline a b c tail (count c) y (c::b::a::tail)
 | next_step i x y past :
 timeline a b c tail i x past -> held x -> controls true x -> (i<64)%Z ->
 timeline a b c tail (i+1)%Z y (x::past).
Inductive track:nat -> Store.t -> seq Store.t -> Prop :=
 | idle x past: track 0 x past
 | accepted x y past: launch x -> track 1 y (x::past)
 | logged a x y past: launch a -> progress x -> amount x y -> track 2 y (x::a::past)
 | computing a b c tail x past: timeline a b c tail (count x) x past -> track 3 x past
 | completed a b c tail x past: timeline a b c tail 64%Z x past -> track 4 x past.
Lemma start x y past:
 track 2 x past -> held x -> controls false x -> size (Store.acc 79712%num x) = 6 ->
 count y=count x -> track 3 y (x::past).
Proof.
 move=> History Hold Control W Eq. inversion History;subst.
 eapply computing. rewrite Eq. econstructor; eassumption.
Qed.
Lemma step_count x y past:
 track 3 x past -> held x -> controls true x -> size (Store.acc 79712%num x) = 6 ->
 Store.acc 79712%num y=step (Store.acc 79712%num x) ->
 track (if term (Store.acc 79712%num x) then 4 else 3) y (x::past).
Proof.
 move=> History Hold Control Width Eq.
 have [[_ Max] [Last Inc]]:=limits _ Width.
 have Bound:(count x < 64)%Z by unfold count;lia.
 inversion History as [| | |a b c tail u rest Trace|];subst.
 have Next:=next_step a b c tail _ x y past Trace Hold Control Bound.
 case T0:(term (Store.acc 79712%num x)).
 - apply (completed a b c tail). have K:count x=63%Z:=(proj1 Last) T0.
   by rewrite K in Next.
 - apply (computing a b c tail). have Y:count y=(count x+1)%Z by rewrite /count Eq (Inc T0).
   by rewrite Y.
Qed.
Theorem source a b c tail n d past:timeline a b c tail n d past ->
 exists steps,past=steps++c::b::a::tail /\ List.Forall held (steps++[::c;b;a]) /\
 launch a /\ progress b /\ controls false c /\ amount b c /\ size (Store.acc 79712%num c) = 6.
Proof.
 move=> T. induction T as [y Start Log Keep S A W|i x y past T IH Hold Control N].
 - exists [::]. split;first reflexivity. split.
   + constructor;first exact Keep. constructor;first exact (proj2 Log).
     constructor;first exact (proj2 Start). constructor.
   + exact (conj Start (conj Log (conj S (conj A W)))).
 - have [steps [Eq [H Rest]]]:=IH. exists (x::steps).
   split;first by rewrite Eq. exact (conj (List.Forall_cons _ Hold H) Rest).
Qed.
Print Assumptions source.
Print Assumptions step_count.
End RFJointDivLedger.
