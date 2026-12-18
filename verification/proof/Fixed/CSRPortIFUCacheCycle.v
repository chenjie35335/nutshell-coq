From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutFixed Require Import CSRPortIFUCacheLaws CSRPortIFUCachePulse.
Module CSRPortIFUCacheCycle.
Import CSRPortIFUCachePulse.CSRPortIFUCachePulse.
Lemma response x:reply x=true -> occupied x=true.
Proof. rewrite /reply /occupied. by move/eqP=> ->. Qed.
Definition report x y (d take enq:bool):=
 sane y /\
 active y=(~~reset x && (~~d && (take || (active x && ~~enq)))) /\
 (enq=true ->active x=true) /\
 (take=true ->active x=false).
Lemma transfer x y d take enq r:
 advance x y d ->
 incoming x=(take && ~~d) ->
 (take=true -> lsb (Store.acc 5597%num x)=true) ->
 send x=((r || d) && lsb (Store.acc 5596%num x)) ->
 enq=(r && (lsb (Store.acc 5596%num x) && ~~d)) ->
 sane x ->report x y d take enq.
Proof.
 move=> [Occ [Kill [Seen [Ready Live]]]] In Allowed Send Enq Safe.
 rewrite Ready in Allowed. rewrite Live in Send,Enq.
 have May:take=true -> occupied x=false.
 { move=> Take. have E:=Allowed Take. move:E. by case:(occupied x). }
 have H:=CSRPortIFUCacheLaws.CSRPortIFUCacheLaws.transition (occupied x) (reply x) (kill x) (seen x) take d r (response x) May Safe.
 unfold CSRPortIFUCacheLaws.CSRPortIFUCacheLaws.update in H.
 cbv zeta in H. destruct H as [A [B [C D]]].
 unfold report,sane,active.
 rewrite Occ In Kill Seen Enq Send.
 have No:take=true ->occupied x && ~~kill x=false.
 { move=> Take. by rewrite (May Take). }
 case:(reset x).
 - exact (conj Logic.eq_refl (conj Logic.eq_refl (conj C No))).
 exact (conj A (conj B (conj C No))).
Qed.
Print Assumptions transfer.
End CSRPortIFUCacheCycle.
