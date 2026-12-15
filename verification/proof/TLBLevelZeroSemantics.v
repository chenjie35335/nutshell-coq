From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts.
Module TLBLevelZeroSemantics.



Definition zero7 := nseq 7 false.
Definition compare_zero (word : bits) :=
 zext (maxn (size word) 1 - size word) word ==
 zext (maxn (size word) 1 - 1) [::false].
(* No store-width assumption: equality determines value, not representation
   length. The node's fit, rather than an assumed length, supplies width seven. *)
Lemma compare_zero_fit word : compare_zero word = true ->
 firrtl.LoCircuit.LoCircuit.fit (Fuint 7) word = zero7.
Proof.
 move/eqP=> Equal.
 have Numeric := f_equal to_nat Equal.
 rewrite !to_nat_zext in Numeric.
 change (to_nat word = 0) in Numeric.
 have Bits : word = zeros (size word).
 { apply/eqP. rewrite -to_nat_zero Numeric. reflexivity. }
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low Bits low_zeros. reflexivity.
Qed.
Lemma compare_zero_zext_fit word n : compare_zero word = true ->
 firrtl.LoCircuit.LoCircuit.fit (Fuint 7) (zext n word) = zero7.
Proof.
 move/eqP=> Equal.
 have Numeric := f_equal to_nat Equal.
 rewrite !to_nat_zext in Numeric.
 change (to_nat word = 0) in Numeric.
 have Bits : zext n word = zeros (size (zext n word)).
 { apply/eqP. rewrite -to_nat_zero to_nat_zext Numeric. reflexivity. }
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low Bits low_zeros. reflexivity.
Qed.
Definition level_compare : fexpr VarOrder.T :=
 @Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (8426%num)) (@Econst VarOrder.T (Fuint 1) [::false]).
Definition level_literal : fexpr VarOrder.T := @Econst VarOrder.T (Fuint 7) zero7.
Definition level_select : fexpr VarOrder.T :=
 @Emux VarOrder.T (@Eref VarOrder.T (9182%num)) (@Eref VarOrder.T (8426%num)) (@Eref VarOrder.T (9173%num)).
Definition level_gate : fexpr VarOrder.T :=
 @Emux VarOrder.T (@Eref VarOrder.T (8436%num)) (@Eref VarOrder.T (9174%num)) (@Eref VarOrder.T (9173%num)).
Definition predicate_compare : fexpr VarOrder.T :=
 @Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (8858%num)) (@Econst VarOrder.T (Fuint 1) [::false]).
Lemma level_zero_choices choices phase path te store :
 TE.vtyp (8426%num) te = Fuint 2 ->
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store (9182%num) level_compare ->
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store (9173%num) level_literal ->
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store (9174%num) level_select ->
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store (8883%num) level_gate ->
 TE.vtyp (8883%num) te = Fuint 7 /\ Store.acc (8883%num) store = zero7.
Proof.
 move=> InputType Compare Literal Select Gate.
 have [TC VC] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ Compare Logic.eq_refl.
 have [TZ VZ] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ Literal Logic.eq_refl.
 have [TS VS] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ Select Logic.eq_refl.
 have [TG VG] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ Gate Logic.eq_refl.
 change (TE.vtyp (9173%num) te = Fuint 7) in TZ.
 change (Store.acc (9173%num) store = zero7) in VZ.
 unfold level_compare in VC. rewrite value_binary in VC.
 cbn [LoFirrtl.type_of_fexpr] in VC. rewrite InputType NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VC.
 change (Store.acc (9182%num) store = [::compare_zero (Store.acc (8426%num) store)]) in VC.
 cbn [level_select LoFirrtl.type_of_fexpr] in TS.
 rewrite InputType TZ in TS. change (TE.vtyp (9174%num) te = Fuint 7) in TS.
 cbn [level_gate LoFirrtl.type_of_fexpr] in TG.
 rewrite TS TZ in TG. change (TE.vtyp (8883%num) te = Fuint 7) in TG.
 have Selected : Store.acc (9174%num) store = zero7.
 { unfold level_select in VS. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in VS.
   cbn [LoFirrtl.type_of_fexpr] in VS. rewrite InputType TZ !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref VC VZ in VS.
   rewrite !zext0 in VS.
   case E: (compare_zero (Store.acc (8426%num) store)) in VS.
   - change (Store.acc (9174%num) store = firrtl.LoCircuit.LoCircuit.fit (Fuint 7) (zext 5 (Store.acc (8426%num) store))) in VS.
     rewrite (compare_zero_zext_fit _ 5 E) in VS. exact VS.
   - change (Store.acc (9174%num) store = zero7) in VS. exact VS. }
 split; first exact TG.
 unfold level_gate in VG. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in VG.
 cbn [LoFirrtl.type_of_fexpr] in VG. rewrite TS TZ !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Selected VZ in VG.
 rewrite !zext0 in VG.
 case: (is_zero (Store.acc (8436%num) store)) in VG; exact VG.
Qed.
Lemma predicate_zero choices phase path te store :
 TE.vtyp (8858%num) te = Fuint 7 ->
 Store.acc (8858%num) store = zero7 ->
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store (8809%num) predicate_compare ->
 Store.acc (8809%num) store = [::true].
Proof.
 move=> Typ Zero Node.
 have [_ Value] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ Node Logic.eq_refl.
 unfold predicate_compare in Value. rewrite value_binary in Value.
 cbn [LoFirrtl.type_of_fexpr] in Value. rewrite Typ NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Zero in Value.
 exact Value.
Qed.
Print Assumptions level_zero_choices.
Print Assumptions predicate_zero.
End TLBLevelZeroSemantics.
