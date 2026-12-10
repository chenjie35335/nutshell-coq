From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require LoExpressionFacts.
Module UIntLiteralComparison.
Lemma value_ref id store te : LoCircuit.LoCircuit.value (@Eref VarOrder.T id) store te=Store.acc id store.
Proof. reflexivity. Qed.
Lemma value_literal width word store te :
 LoCircuit.LoCircuit.value (@Econst VarOrder.T (Fuint width) word) store te=zext (width-size word) word.
Proof. reflexivity. Qed.
(* Width-parametric form of ParameterizedRFTransitionCone's checked
   unsigned literal comparison; no DUT or register-index restriction. *)
Theorem normalized source width literal_width literal encoding store te :
 TE.vtyp source te=Fuint width -> size (Store.acc source store)=width ->
 size literal=literal_width -> literal_width<=width ->
 zext (width-literal_width) literal=encoding ->
 LoCircuit.LoCircuit.value (@Eprim_binop VarOrder.T (Bcomp Beq)
 (@Econst VarOrder.T (Fuint literal_width) literal) (@Eref VarOrder.T source)) store te=
 [::Store.acc source store==encoding].
Proof.
 move=> SourceType SourceWidth LiteralWidth Bound Encoding.
 rewrite LoExpressionFacts.value_binary. cbn [LoFirrtl.type_of_fexpr].
 rewrite SourceType value_ref value_literal LiteralWidth subnn zext0.
 cbn [LoFirrtl.ebinop_op LoFirrtl.binop_bcmp].
 rewrite LiteralWidth SourceWidth (maxn_idPr Bound) subnn zext0 Encoding eq_sym. reflexivity.
Qed.
Print Assumptions normalized.
End UIntLiteralComparison.
