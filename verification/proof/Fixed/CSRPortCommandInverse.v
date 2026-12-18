From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts DecoderMaskSemantics DecoderMaskDisjoint.
From NutFixed Require Import CSRPortPriority.
From NutFixed Require Import CSRPortCommandTable.
Module CSRPortCommandInverse.
Import CSRPortCommandTable.CSRPortCommandTable.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortPriority.CSRPortPriority.
Definition tags:=[::(bits_mask Call,zeros 64);
 (bits_mask Call,encoded Call);(bits_mask Break,encoded Break);(bits_mask Sret,encoded Sret);
 (bits_mask Mret,encoded Mret);(bits_mask CompactBreak,encoded CompactBreak)].
Definition decoded word :=
 exists k,List.In k tags /\ k.2 = low 64 (andB word k.1).
Definition leaf_ok r:=bounded r &&
 has (fun k:bits*bits=> (padded 64 (mask r)==k.1) && (padded 64 (tag r)==k.2)) tags.
Lemma low_extend m d x:low m (zext d x)=low m x.
Proof.
 elim:m x=>[|m IH] x;first by rewrite !low0.
 case:x=>[|b x].
 - by rewrite /zext cat0s low_zeros low_nil.
 rewrite /zext cat_cons !low_cons. by rewrite (IH x).
Qed.
Definition extend n m x := low n (zext (n-m) x).
Definition wins u n f := (low 3 u == from_nat 3 3) && (low n f == zeros n).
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
 move=> E Hit /andP[B Cases].
 have T:=tested choices phase s te src a Word u tail E B.
 have /hasP [k Mem /andP[/eqP Mask /eqP Eq]]:=Cases. rewrite Mask in T. have Match:=eqP (Logic.eq_trans (Logic.eq_sym T) Hit).

 have In:List.In k tags.
 { move:Mem. generalize tags. elim=>[|a0 xs IH] //=.
   rewrite inE. move/orP=>[/eqP ->|M];[by left|right;exact (IH M)]. }
 exists k. exact (conj In (Logic.eq_trans (Logic.eq_sym Eq) Match)).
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
 - move/andP=>[/andP[/andP[/andP[/andP[/eqP Test /eqP W] /eqP Len] Z] /implyP Pack] OK].
   have A:=select choices phase s te src a u tail U.
   have B:=select choices phase s te src b f rest' F.
   rewrite W Len subnn zext0 in A. rewrite -Test in B.
   cbn [root]. rewrite A B. case Hit:(~~is_zero (Store.acc (test u) s)).
   + move=> H. exact (recover a u tail U Hit (Pack H)).
   + move/andP=>[/eqP Unit /eqP NZ].
     apply (IH rest' (CSRPortPriority.CSRPortPriority.rest choices phase s te src a _ _ U)
       (CSRPortPriority.CSRPortPriority.rest choices phase s te src b _ _ F) OK).
     apply/andP. split.
     * apply/eqP. by rewrite (low_low _ (leqnn 3)) in Unit.
     * apply/eqP. have Q:=f_equal (low (width b rest')) NZ.
       by rewrite !(low_low _ Z) low_extend low_zeros in Q.
Qed.
End Runtime.
Print Assumptions reverse.
End CSRPortCommandInverse.
