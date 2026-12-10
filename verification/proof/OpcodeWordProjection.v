From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts.
Module OpcodeWordProjection.
Lemma opcode_value_unary operation expression store te :
 LoCircuit.LoCircuit.value (@Eprim_unop VarOrder.T operation expression) store te=
 LoFirrtl.eunop_op operation (LoFirrtl.type_of_fexpr expression te)(LoCircuit.LoCircuit.value expression store te).
Proof.
 unfold LoCircuit.LoCircuit.value. simpl.
 have [word Eval]:=expression_without_memory_preserves_register_store expression Store.empty store te.
 by rewrite Eval.
Qed.
Lemma extract_low_full high_index word : extract high_index 0 word=low(high_index+1)word.
Proof.
 rewrite /extract subn0.
 have Full:=@high_size (low(high_index+1)word). rewrite size_low in Full. exact Full.
Qed.
Lemma extract_node_low choices phase path te store sink source source_width high_index n :
 n <= high_index+1 -> TE.vtyp source te=Fuint source_width ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Eprim_unop VarOrder.T(Uextr high_index 0)(@Eref VarOrder.T source)) ->
 low n(Store.acc sink store)=low n(Store.acc source store).
Proof.
 intros Bound SourceType Equation.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy
 choices phase path te store sink _ Equation Logic.eq_refl.
 rewrite opcode_value_unary in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite SourceType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 cbn [LoFirrtl.eunop_op] in Value.
 rewrite subn0 in Value.
 rewrite Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low extract_low_full.
 by rewrite (low_low _ Bound) (low_low _ Bound).
Qed.
Print Assumptions extract_node_low.
End OpcodeWordProjection.
