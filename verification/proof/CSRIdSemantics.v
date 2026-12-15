From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import X0ConnectionEquations ParameterizedRFTransitionCone LoExpressionFacts.
Module CSRIdSemantics.





Definition zero64 := nseq 64 false.
Lemma fit_zero64 : firrtl.LoCircuit.LoCircuit.fit (Fuint 64) zero64 = zero64.
Proof. reflexivity. Qed.
Lemma alias_node_zero choices phase path te store sink source :
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink (@Eref VarOrder.T source) ->
 TE.vtyp source te = Fuint 64 -> Store.acc source store = zero64 ->
 TE.vtyp sink te = Fuint 64 /\ Store.acc sink store = zero64.
Proof.
 move=> Node Source Zero.
 have [Typ Value] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Node Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Typ, Value.
 rewrite Source in Typ, Value. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Zero fit_zero64 in Value.
 split; assumption.
Qed.
Lemma alias_connection_zero choices phase path te store sink source :
 NutProof.X0ConnectionEquations.X0ConnectionEquations.final_connection_equation choices phase path te store sink (@Eref VarOrder.T source) ->
 TE.vtyp sink te = Fuint 64 -> Store.acc source store = zero64 ->
 Store.acc sink store = zero64.
Proof.
 move=> [word [Value Sink]] Typ Zero.
 change (Some (Store.acc source store) = Some word) in Value.
 have Word := Some_inj Value. rewrite -Word Typ Zero fit_zero64 in Sink. exact Sink.
Qed.
Lemma literal_node_zero choices phase path te store sink :
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink (@Econst VarOrder.T (Fuint 64) zero64) ->
 TE.vtyp sink te = Fuint 64 /\ Store.acc sink store = zero64.
Proof.
 move=> Node.
 have [Typ Value] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Node Logic.eq_refl.
 split; first exact Typ.
 change (Store.acc sink store = zero64) in Value. exact Value.
Qed.
Lemma equality_node_zero choices phase path te store sink left right :
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T left) (@Eref VarOrder.T right)) ->
 TE.vtyp left te = Fuint 64 -> TE.vtyp right te = Fuint 64 ->
 Store.acc left store = zero64 -> Store.acc right store = zero64 ->
 Store.acc sink store = [::true].
Proof.
 move=> Node Left Right LZ RZ.
 have [_ Value] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Node Logic.eq_refl.
 rewrite value_binary in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite Left Right !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref LZ RZ in Value.
 rewrite unsigned_equality_reflexive in Value. exact Value.
Qed.
Lemma mux_zero64 condition left right te store :
 LoFirrtl.type_of_fexpr left te = Fuint 64 ->
 LoFirrtl.type_of_fexpr right te = Fuint 64 ->
 firrtl.LoCircuit.LoCircuit.value left store te = zero64 -> firrtl.LoCircuit.LoCircuit.value right store te = zero64 ->
 firrtl.LoCircuit.LoCircuit.value (@Emux VarOrder.T condition left right) store te = zero64.
Proof.
 move=> LT RT LZ RZ. rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux64 _ _ _ _ _ LT RT) LZ RZ.
 by case: (is_zero _).
Qed.
Lemma reset_hold_zero64 reset reg te store :
 TE.vtyp reg te = Fuint 64 -> Store.acc reg store = zero64 ->
 firrtl.LoCircuit.LoCircuit.value (@Emux VarOrder.T (@Eref VarOrder.T reset)
 (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T reg)) store te = zero64.
Proof.
 move=> Typ Zero. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux. cbn [LoFirrtl.type_of_fexpr].
 rewrite Typ !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Zero.
 case: (is_zero (Store.acc reset store)); reflexivity.
Qed.
Print Assumptions alias_node_zero.
Print Assumptions alias_connection_zero.
Print Assumptions literal_node_zero.
Print Assumptions equality_node_zero.
Print Assumptions mux_zero64.
Print Assumptions reset_hold_zero64.
End CSRIdSemantics.
