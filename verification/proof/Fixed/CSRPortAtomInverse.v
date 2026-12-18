From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts DecoderMaskSemantics DecoderMaskDisjoint.
From NutFixed Require Import CSRPortPriority.
Module CSRPortAtomInverse.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortPriority.CSRPortPriority.
Definition decoded word := low 7 word = from_nat 7 47.
Definition leaf_ok r := bounded r && (low 7 (padded 64 (mask r)) == ones 7) &&
 (low 7 (padded 64 (tag r)) == from_nat 7 47).
Lemma keep n x m : low n m = ones n -> low n (andB x m)=low n x.
Proof.
 elim:n x m=> [|n IH] x m;first by rewrite !low0.
 case:m=> [|[|] m].
 - by rewrite low_nil.
 - rewrite low_cons. move=> E. injection E as T.
   case:x=>[|h x].
   + rewrite /andB /lift0 lift_nil_cons low_cons. rewrite (IH [::] m T). by rewrite !low_nil.
   + rewrite /andB /lift0 lift_cons low_cons. rewrite (IH x m T). by rewrite low_cons andbT.
 - by rewrite low_cons.
Qed.
Lemma raised n x k: nth false (low n x) k=true -> nth false x k=true.
Proof.
 elim:n x k=>[|n IH] x k;first by rewrite low0 nth_nil.
 case:x=>[|b x].
 - rewrite low_nil /zeros nth_nseq. by case:(k<n.+1).
 rewrite low_cons. case:k=>[|k];first by []. exact (IH x k).
Qed.
Lemma extend_bit d x k:nth false (zext d x) k=true -> nth false x k=true.
Proof.
 rewrite /zext nth_cat. case:(k<size x);first by [].
 rewrite /zeros nth_nseq. by case:(k-size x<d).
Qed.
Definition extend n m x := low n (zext (n-m) x).
Definition wins u (n:nat) f := (low 3 u == from_nat 3 1) && nth false f 5.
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
   (extend n m (zeros m) == zeros n) &&
   (wins (low 3 (padded 3 (payload u))) n (low n (padded n (payload f))) ==> leaf_ok u) &&
   checked a b tail rest
 | _,_=>false
 end.
Section Runtime.
Variables (choices:LoFormalExpr.LoFormalExpr.invalid_choices) (phase:LoFormalExpr.LoFormalExpr.formal_phase)
 (s:Store.t) (te:TE.env) (src:VarOrder.T).
Hypothesis Word:TE.vtyp src te=Fuint 64.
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
Lemma recover a u tail :
 equations choices phase s te src a (u::tail) ->
 ~~is_zero (Store.acc (test u) s) -> leaf_ok u -> decoded (Store.acc src s).
Proof.
 move=> E Hit /andP[/andP[B /eqP Mask] /eqP Tag].
 have T:=tested choices phase s te src a Word u tail E B.
 have Match:=eqP (Logic.eq_trans (Logic.eq_sym T) Hit).
 unfold decoded. rewrite Match (low_low _ (Logic.eq_refl true:7<=64)) (keep _ _ _ Mask) in Tag.
 exact Tag.
Qed.
Theorem reverse a b us fs :
 equations choices phase s te src a us ->
 equations choices phase s te src b fs ->
 checked a b us fs ->
 wins (Store.acc (root a us) s) (width b fs) (Store.acc (root b fs) s) ->
 decoded (Store.acc src s).
Proof.
 elim:us fs=>[|u tail IH] [|f rest'] U F //.
 - move/andP=>[/andP[/andP[/eqP P /eqP Q] A] B].
   cbn [root]. rewrite (bottom a U) (bottom b F) -P Q.
   case:(~~ is_zero (Store.acc (condition a) s));[by rewrite (negbTE A)|by rewrite (negbTE B)].
 - move/andP=>[/andP[/andP[/andP[/andP[/eqP Test /eqP W] /eqP Len] /eqP Z] /implyP Pack] OK].
   have A:=select choices phase s te src a u tail U.
   have B:=select choices phase s te src b f rest' F.
   rewrite W Len subnn zext0 in A. rewrite -Test in B.
   cbn [root]. rewrite A B. case Hit:(~~is_zero (Store.acc (test u) s)).
   + move=> H. exact (recover a u tail U Hit (Pack H)).
   + move/andP=>[/eqP Unit NZ].
     apply (IH rest' (CSRPortPriority.CSRPortPriority.rest choices phase s te src a _ _ U)
       (CSRPortPriority.CSRPortPriority.rest choices phase s te src b _ _ F) OK).
     apply/andP. split.
     * apply/eqP. by rewrite (low_low _ (leqnn 3)) in Unit.
     * exact (extend_bit _ _ _ (raised _ _ _ NZ)).
Qed.
End Runtime.
Print Assumptions reverse.
End CSRPortAtomInverse.
