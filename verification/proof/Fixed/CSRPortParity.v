From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
Module CSRPortParity.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Lemma zip_shape x y : lsb x=lsb y ->
 extzip0 x y=[::] \/ exists b rest,extzip0 x y=(b,b)::rest.
Proof.
 case:x=>[|[|] x];case:y=>[|[|] y];move=> E;try discriminate;first by left.
 all:right;eexists;eexists;reflexivity.
Qed.
Lemma even x y:lsb x=lsb y ->
 extract 0 0 (LoCircuit.LoCircuit.fit (Fuint 64) (LoFirrtl.addB_ext x y))=[::false].
Proof.
 move=> P. rewrite -(@low_as_extract 1 _ Logic.eq_refl) fit_uint_low (low_low _ (Logic.eq_refl true:1<=64)).
 rewrite /LoFirrtl.addB_ext /LoFirrtl.adcB_ext /LoFirrtl.full_adder_ext.
 case:(zip_shape _ _ P)=>[->|[[|] [r ->]]];first reflexivity.
 - change (low 1 (let '(c,z):=(let '(a,w):=full_adder_zip true r in (a,false::w)) in rcons z c)=[::false]).
   case:(full_adder_zip true r)=>c z. by rewrite /= low_cons low0.
 - change (low 1 (let '(c,z):=(let '(a,w):=full_adder_zip false r in (a,false::w)) in rcons z c)=[::false]).
   case:(full_adder_zip false r)=>c z. by rewrite /= low_cons low0.
Qed.
Print Assumptions even.
End CSRPortParity.
