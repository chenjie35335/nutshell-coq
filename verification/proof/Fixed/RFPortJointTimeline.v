From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
Module RFJointTimeline.
Section Split.
Variable T:Type.
Variable held:T->Prop.
Lemma boundary (x:T) older newer launch past :
 x::older=newer++launch::past ->
 let blocked:=behead (newer++[::launch]) in
 older=blocked++past /\ forall stalls, newer++launch::stalls=x::(blocked++stalls).
Proof.
 move=> Split blocked.
 have Eq:x::blocked=newer++[::launch].
 { unfold blocked. move:Split. generalize newer. case=>[|a b] E;have Same:=f_equal (head x) E.
   - change (x=launch) in Same. by rewrite Same.
   - change (x=a) in Same. by rewrite Same. }
 have Shape:x::older=(x::blocked)++past by rewrite Eq -catA Split.
 split;first exact (f_equal (@behead T) Shape).
 move=> stalls. change (newer++([::launch]++stalls)=(x::blocked)++stalls).
 by rewrite Eq catA.
Qed.
Lemma combine blocked stalls :
 List.Forall held blocked -> List.Forall held stalls -> List.Forall held (blocked++stalls).
Proof.
 move=> A B. exact (proj2 (@List.Forall_app T held blocked stalls) (conj A B)).
Qed.
End Split.
Lemma nonempty {A:Type} (xs:seq A):xs<>[::] -> 0<size xs.
Proof.
 case:xs=>[|a b] H;last reflexivity. exact (False_ind _ (H Logic.eq_refl)).
Qed.
Print Assumptions boundary.
End RFJointTimeline.
