From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts DecoderMaskSemantics DecoderMaskDisjoint.
From NutFixed Require Import CSRPortPriority.
Module CSRPortIFUFaultInverse.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortPriority.CSRPortPriority.
Definition slow u:=(low 3 u == from_nat 3 1) || (low 3 u == from_nat 3 2).
Definition wins u n f := slow u && (f == zeros n).
Lemma shorten n m x:m<=n -> size x=m ->low n (zext (n-m) x)=zeros n -> x=zeros m.
Proof.
 move=> Le W H. have Eq:=f_equal (low m) H.
 rewrite (low_low _ Le) low_zeros in Eq.
 have A:=@low_zext (n-m) x. by rewrite W in A;rewrite A in Eq.
Qed.
Fixpoint checked a b us fs :=
 match us,fs with
 | [::],[::] =>
   let n:=width b [::] in
   (condition a == condition b) && (width a [::] == 3) &&
   ~~wins (low 3 (padded 3 (left a))) n (low n (padded n (left b))) &&
   ~~wins (low 3 (padded 3 (right a))) n (low n (padded n (right b)))
 | u::tail, f::rest =>
   let n:=width b fs in let m:=width b rest in
   (test u == test f) && (width a us == 3) && (width a tail == 3) &&
   (m <= n) &&
   ~~wins (low 3 (padded 3 (payload u))) n (low n (padded n (payload f))) &&
   checked a b tail rest
 | _,_=>false
 end.
Section Runtime.
Variables (choices:LoFormalExpr.LoFormalExpr.invalid_choices) (phase:LoFormalExpr.LoFormalExpr.formal_phase)
 (s:Store.t) (te:TE.env) (src:VarOrder.T).

Lemma bottom b : equations choices phase s te src b [::] ->
 Store.acc (final b) s =
 low (width b [::]) (if ~~is_zero (Store.acc (condition b) s)
   then padded (width b [::]) (left b) else padded (width b [::]) (right b)).
Proof.
 move=> H.
 have [_ E]:=node_legacy _ _ _ _ _ _ _ (H (final b)
   (@Emux VarOrder.T (ref (condition b)) (lit (left b)) (lit (right b))) ltac:(by left)) Logic.eq_refl.
 unfold ref,lit in E. rewrite value_mux value_ref !value_literal in E.
 cbn [L.type_of_fexpr] in E. rewrite fit_uint_low in E.
 rewrite E. unfold padded. cbn [width]. rewrite !maximum ?subnn ?zext0. reflexivity.
Qed.
Lemma count b tail:equations choices phase s te src b tail ->
 size (Store.acc (root b tail) s) = width b tail.
Proof.
 destruct tail as [|r tail];move=> E.
 - cbn [root]. by rewrite (bottom b E) size_low.
 - cbn [root]. by rewrite (select choices phase s te src b r tail E) size_low.
Qed.
Theorem reverse a b us fs :
 equations choices phase s te src a us ->
 equations choices phase s te src b fs ->
 checked a b us fs ->
 wins (Store.acc (root a us) s) (width b fs) (Store.acc (root b fs) s) ->
 False.
Proof.
 elim:us fs=>[|u tail IH] [|f rest'] U F //.
 - move/andP=>[/andP[/andP[/eqP P /eqP Q] A] B].
   cbn [root]. rewrite (bottom a U) (bottom b F) -P Q.
   case:(~~ is_zero (Store.acc (condition a) s));[by rewrite (negbTE A)|by rewrite (negbTE B)].
 - move/andP=>[/andP[/andP[/andP[/andP[/eqP Test /eqP W] /eqP Len] Z] Pack] OK].
   have A:=select choices phase s te src a u tail U.
   have B:=select choices phase s te src b f rest' F.
   rewrite W Len subnn zext0 in A. rewrite -Test in B.
   cbn [root]. rewrite A B. case Hit:(~~is_zero (Store.acc (test u) s)).
   + by rewrite (negbTE Pack).
   + move/andP=>[Unit /eqP Invalid].
     have Rest:=CSRPortPriority.CSRPortPriority.rest choices phase s te src b _ _ F.
     apply (IH rest' (CSRPortPriority.CSRPortPriority.rest choices phase s te src a _ _ U) Rest OK).
     apply/andP. split.
     * by rewrite /slow (low_low _ (leqnn 3)) in Unit.
     * apply/eqP. exact (shorten _ _ _ Z (count _ _ Rest) Invalid).
Qed.
End Runtime.
Print Assumptions reverse.
End CSRPortIFUFaultInverse.
