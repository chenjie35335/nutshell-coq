From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
Module UIntForwardingFacts.



Lemma fit_one_head word : firrtl.LoCircuit.LoCircuit.fit (Fuint 1) word=[::head false word].
Proof. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. destruct word; first reflexivity. by rewrite low_cons low0. Qed.
Lemma head_andB a b : head false (andB a b)=head false a && head false b.
Proof. destruct a,b; reflexivity. Qed.
Lemma band_fitted_true a b : firrtl.LoCircuit.LoCircuit.fit (Fuint 1)(andB a b)=[::true] ->
 firrtl.LoCircuit.LoCircuit.fit (Fuint 1) a=[::true] /\ firrtl.LoCircuit.LoCircuit.fit (Fuint 1) b=[::true].
Proof.
 rewrite !fit_one_head head_andB.
 destruct (head false a),(head false b); cbn; move=> Equal; try discriminate Equal; split; reflexivity.
Qed.
Theorem and_node_true choices phase path te store sink lhs rhs :
 TE.vtyp lhs te=Fuint 1 -> TE.vtyp rhs te=Fuint 1 ->
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T lhs)(@Eref VarOrder.T rhs)) ->
 Store.acc sink store=[::true] ->
 firrtl.LoCircuit.LoCircuit.fit (Fuint 1)(Store.acc lhs store)=[::true] /\ firrtl.LoCircuit.LoCircuit.fit (Fuint 1)(Store.acc rhs store)=[::true].
Proof.
 move=> Left Right Equation Out.
 have [_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Equation erefl.
 rewrite value_binary in Value. cbv beta iota zeta delta [LoFirrtl.type_of_fexpr] in Value.
 rewrite Left Right !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 cbn [LoFirrtl.ebinop_op] in Value. rewrite !zext0 in Value.
 change (Store.acc sink store=firrtl.LoCircuit.LoCircuit.fit (Fuint 1)(andB (Store.acc lhs store)(Store.acc rhs store))) in Value.
 apply band_fitted_true. rewrite -Value. exact Out.
Qed.
Theorem fitted_node_true choices phase path te store sink body :
 TE.vtyp sink te=Fuint 1 -> firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink body ->
 firrtl.LoCircuit.LoCircuit.fit (Fuint 1)(Store.acc sink store)=[::true] -> Store.acc sink store=[::true].
Proof.
 move=> Typ [Body [word [Value Sink]]] Fitted.
 rewrite -Body Typ in Sink.
 rewrite Sink NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Fitted. rewrite Sink. exact Fitted.
Qed.
Theorem equal_five_node_true choices phase path te store sink lhs rhs :
 TE.vtyp lhs te=Fuint 5 -> TE.vtyp rhs te=Fuint 5 ->
 size(Store.acc lhs store)=5 -> size(Store.acc rhs store)=5 ->
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Eprim_binop VarOrder.T (Bcomp Beq)(@Eref VarOrder.T lhs)(@Eref VarOrder.T rhs)) ->
 Store.acc sink store=[::true] -> Store.acc lhs store=Store.acc rhs store.
Proof.
 move=> Left Right SL SR Equation Out.
 have [_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Equation erefl.
 rewrite value_binary in Value. cbv beta iota zeta delta [LoFirrtl.type_of_fexpr] in Value.
 rewrite Left Right !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 cbn [LoFirrtl.ebinop_op LoFirrtl.binop_bcmp] in Value.
 rewrite SL SR maxnn subnn !zext0 in Value.
 change (Store.acc sink store=[::Store.acc lhs store==Store.acc rhs store]) in Value.
 rewrite Out in Value. apply/eqP.
 symmetry. exact (f_equal (@head bool false) Value).
Qed.
Print Assumptions and_node_true.
Print Assumptions fitted_node_true.
Print Assumptions equal_five_node_true.
End UIntForwardingFacts.
