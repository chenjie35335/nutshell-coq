From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import ParameterizedRFTransitionCone.
From NutFixed Require Import TLBReadMuxGeneral.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.

Module TLBReadFieldPolicy.
Import TLBReadMuxGeneral.TLBReadMuxGeneral.
(* Exact local port boundaries, before registered assertion enables. *)
Lemma default_match {A:Type} (fallback word:A) (pick:bool) :
 (if pick then word else fallback)=word <-> pick=true \/ word=fallback.
Proof.
 destruct pick.
 - split;move=> _;[by left|reflexivity].
 - split.
   + move=> E. right. symmetry. exact E.
   + move=> [Bad|E];[discriminate Bad|symmetry;exact E].
Qed.
Lemma data_match s :
 Store.acc (4275%num) s=
   (if selected s then C.fit (Fuint 64) (Store.acc (3605%num) s) else zeros 64) ->
 (Store.acc (4275%num) s=C.fit (Fuint 64) (Store.acc (3605%num) s) <->
  selected s=true \/ C.fit (Fuint 64) (Store.acc (3605%num) s)=zeros 64).
Proof. move=> Value. rewrite Value. exact (default_match _ _ _). Qed.
Lemma address_match s :
 Store.acc (4278%num) s=
   (if selected s then zext 32 (Store.acc (3649%num) s) else zeros 64) ->
 (Store.acc (4278%num) s=zext 32 (Store.acc (3649%num) s) <->
  selected s=true \/ zext 32 (Store.acc (3649%num) s)=zeros 64).
Proof. move=> Value. rewrite Value. exact (default_match _ _ _). Qed.
Lemma valid_match s : Store.acc (4280%num) s=[::selected s] ->
 (Store.acc (4280%num) s=[::true] <-> selected s=true).
Proof.
 move=> Value. rewrite Value. split.
 - by move=> [= E].
 - by move=> E;rewrite E.
Qed.
End TLBReadFieldPolicy.
Print Assumptions TLBReadFieldPolicy.data_match.
Print Assumptions TLBReadFieldPolicy.address_match.
Print Assumptions TLBReadFieldPolicy.valid_match.
