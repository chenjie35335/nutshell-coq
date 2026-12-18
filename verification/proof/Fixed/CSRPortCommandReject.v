From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts DecoderMaskSemantics DecoderMaskDisjoint.
From NutFixed Require Import CSRPortPriority.
From NutFixed Require Import CSRPortCommandTable.
From NutFixed Require Import CSRPortCommandInverse.
Module CSRPortCommandReject.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortPriority.CSRPortPriority CSRPortCommandInverse.CSRPortCommandInverse.
Fixpoint checked a b c us fs ks :=
 match us,fs,ks with
 | [::],[::],[::] =>
   let n:=width b [::] in
   (condition a == condition b) && (condition a == condition c) && (width a [::] == 3) &&
   ~~wins (low 3 (padded 3 (left a))) n (low n (padded n (left b))) &&
   (low (width c [::]) (padded (width c [::]) (right c)) == zeros (width c [::]))
 | u::tail, f::rest,k::kt =>
   let n:=width b fs in let m:=width b rest in
   (test u == test f) && (test u == test k) && (width a us == 3) && (width a tail == 3) &&
   (m <= n) &&
   (wins (low 3 (padded 3 (payload u))) n (low n (padded n (payload f))) ==> leaf_ok u) &&
   checked a b c tail rest kt
 | _,_,_=>false
 end.
Section Runtime.
Variables (choices:LoFormalExpr.LoFormalExpr.invalid_choices) (phase:LoFormalExpr.LoFormalExpr.formal_phase)
 (s:Store.t) (te:TE.env) (src:VarOrder.T).
Hypothesis Word:TE.vtyp src te=Fuint 64.
Theorem reverse a b c us fs ks :
 equations choices phase s te src a us ->
 equations choices phase s te src b fs ->
 equations choices phase s te src c ks ->
 checked a b c us fs ks ->
 wins (Store.acc (root a us) s) (width b fs) (Store.acc (root b fs) s) ->
 decoded (Store.acc src s) \/ Store.acc (root c ks) s = zeros (width c ks).
Proof.
 elim:us fs ks=>[|u tail IH] [|f rest'] [|k kt] U F K //.
 - move/andP=>[/andP[/andP[/andP[/eqP P /eqP J] /eqP Q] A] /eqP B].
   cbn [root]. rewrite (bottom _ _ _ _ _ a U) (bottom _ _ _ _ _ b F) (bottom _ _ _ _ _ c K) -P -J Q.
   case:(~~ is_zero (Store.acc (condition a) s));[by rewrite (negbTE A)|move=> _;right;exact B].
 - move/andP=>[/andP[/andP[/andP[/andP[/andP[/eqP Test /eqP T] /eqP W] /eqP Len] Z] /implyP Pack] OK].
   have A:=select choices phase s te src a u tail U.
   have B:=select choices phase s te src b f rest' F.
   have D:=select choices phase s te src c k kt K.
   rewrite W Len subnn zext0 in A. rewrite -Test in B. rewrite -T in D.
   cbn [root]. rewrite A B D. case Hit:(~~is_zero (Store.acc (test u) s)).
   + move=> H. left. exact (recover _ _ _ _ _ Word a u tail U Hit (Pack H)).
   + move/andP=>[/eqP Unit /eqP NZ].
     have Prev:wins (Store.acc (root a tail) s) (width b rest') (Store.acc (root b rest') s).
     { apply/andP. split.
       * apply/eqP. by rewrite (low_low _ (leqnn 3)) in Unit.
       * apply/eqP. have Q:=f_equal (low (width b rest')) NZ.
         by rewrite !(low_low _ Z) low_extend low_zeros in Q. }
     have [Good|Absent]:=IH rest' kt (CSRPortPriority.CSRPortPriority.rest choices phase s te src a _ _ U)
       (CSRPortPriority.CSRPortPriority.rest choices phase s te src b _ _ F)
       (CSRPortPriority.CSRPortPriority.rest choices phase s te src c _ _ K) OK Prev.
     * by left.
     * right. by rewrite Absent low_extend low_zeros.
Qed.
End Runtime.
Print Assumptions reverse.
End CSRPortCommandReject.
