From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts DecoderMaskSemantics DecoderMaskDisjoint.
From NutFixed Require Import CSRPortPriority.
From NutFixed Require Import CSRPortAtomInverse.
Module RFJointKindInverse.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortPriority.CSRPortPriority.
Definition matched word r := padded 64 (tag r) = low 64 (andB word (padded 64 (mask r))).
Definition writing r := nth false (payload r) 2.
Definition legal_footer f:= ~~nth false (left f) 2 && ~~nth false (right f) 2.
Lemma extend n d x: nth false (low n (zext d x)) 2=true -> nth false x 2=true.
Proof. move=> H. exact (CSRPortAtomInverse.CSRPortAtomInverse.extend_bit _ _ _ (CSRPortAtomInverse.CSRPortAtomInverse.raised _ _ _ H)). Qed.
Theorem reverse choices phase s te src a xs:
 TE.vtyp src te=Fuint 64 ->
 equations choices phase s te src a xs ->
 legal_footer a -> all bounded xs ->
 nth false (Store.acc (root a xs) s) 2=true ->
 exists r, List.In r xs /\ writing r /\ matched (Store.acc src s) r.
Proof.
 move=> Word. elim:xs=>[|u tail IH] E Foot.
 - move=> _. have /andP[A B]:=Foot. cbn [root].
   rewrite (CSRPortAtomInverse.CSRPortAtomInverse.bottom choices phase s te src a E).
   case:(~~is_zero (Store.acc (condition a) s))=>Hit; have H:=extend _ _ _ Hit.
   + by rewrite (negbTE A) in H.
   + by rewrite (negbTE B) in H.
 - move/andP=>[Bound Rest].
   have Link:=select choices phase s te src a u tail E.
   cbn [root]. rewrite Link. case Test:(~~is_zero (Store.acc (test u) s))=>Hit.
   + exists u. split;first by left. split;first exact (extend _ _ _ Hit).
     have Compare:=tested choices phase s te src a Word u tail E Bound.
     exact (eqP (Logic.eq_trans (Logic.eq_sym Compare) Test)).
   + have [r [Member Valid]]:=IH (CSRPortPriority.CSRPortPriority.rest choices phase s te src a _ _ E)
        Foot Rest (extend _ _ _ Hit).
     exists r. split;first by right. exact Valid.
Qed.
Print Assumptions reverse.
End RFJointKindInverse.
