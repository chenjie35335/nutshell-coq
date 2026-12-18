From Coq Require Import ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ParameterizedRFTransitionCone.
From NutFixed Require Import CSRPortIFUIncrement.
Module CSRPortIFUOffsets.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition fit n x:=LoCircuit.fit (Fuint n) x.
Definition region p:=extract 38 3 p.
Definition slice q p:=fit 3 q++region p.
Lemma section (p:bits):size p= 39 ->p=slice (extract 2 0 p) p.
Proof.
 move=> Width. unfold slice,fit,region. rewrite fit_uint_low.
 have A:low 3 (extract 2 0 p)=extract 2 0 p.
 { have H:size (extract 2 0 p)= 3 by rewrite size_extract.
   by rewrite -H low_size. }
 rewrite A -(@low_as_extract 3 _ Logic.eq_refl).
 exact (CSRPortIFUIncrement.CSRPortIFUIncrement.split p Width).
Qed.
Lemma three q:extract 2 0 q=fit 3 q.
Proof. by rewrite /fit fit_uint_low (@low_as_extract 3 _ Logic.eq_refl). Qed.
Lemma trim q p:fit 39 (slice q p)=slice q p.
Proof.
 unfold fit at 1. rewrite fit_uint_low.
 have S:size (slice q p)= 39 by rewrite /slice /fit /region size_cat fit_uint_low size_low size_extract.
 by rewrite -S low_size.
Qed.
Lemma same q p:slice (fit 3 q) p=slice q p.
Proof. by rewrite /slice /fit !fit_uint_low (low_low _ (leqnn 3)). Qed.
Lemma add (a b c r u v:bool) l p:
 fit 3 l=[::a;b;c] ->
 ~~a && (if b then ~~c && ~~r && ~~v else r && ~~u)=true ->
 fit 39 (LoFirrtl.addB_ext (slice l p) (if r then [::false;true] else [::false;false;true]))=
 slice (LoFirrtl.addB_ext (fit 3 l) (if r then [::false;true;false] else [::false;false;true])) p.
Proof.
 move=> Low More. unfold slice. rewrite Low. clear Low.
 unfold fit. rewrite !fit_uint_low.
 have Upper:size (region p)= 36 by rewrite /region size_extract.
 destruct r.
 - have B:b=false by move:More;case:b;case:a;case:c;case:v.
   exact (CSRPortIFUIncrement.CSRPortIFUIncrement.inc2 a b c _ Upper B).
 have C:c=false by move:More;case:b;case:a;case:c;case:v.
 subst c. exact (CSRPortIFUIncrement.CSRPortIFUIncrement.inc4 a b _ Upper).
Qed.
Print Assumptions add.
End CSRPortIFUOffsets.
