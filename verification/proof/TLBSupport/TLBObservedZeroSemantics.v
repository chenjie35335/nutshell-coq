From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts.

Module TLBObservedZeroSemantics.
(* These widths are the actual widths of the delayed TLB observation fields.
   No processor model is imported into this local semantic layer. *)
Lemma zero_comparison choices phase path te store source sink width :
  (width = 1 \/ width = 7 \/ width = 64) ->
  TE.vtyp source te = Fuint width ->
  Store.acc source store = nseq width false ->
  LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation
    choices phase path te store sink
    (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T source)
      (@Econst VarOrder.T (Fuint 1) [:: false])) ->
  Store.acc sink store = [:: true].
Proof.
  move=> Width Typ Zero Node.
  have [_ Value] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy
    choices phase path te store sink _ Node Logic.eq_refl.
  rewrite value_binary in Value.
  cbn [LoFirrtl.type_of_fexpr] in Value.
  rewrite Typ ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Zero in Value.
  destruct Width as [Width | [Width | Width]]; subst width; exact Value.
Qed.
End TLBObservedZeroSemantics.
