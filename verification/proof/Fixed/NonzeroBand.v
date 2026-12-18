From NutFixed Require SharedCircuitAliases.
From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts MscratchWriteOwnerZero.
Module NonzeroBand.
Export SharedCircuitAliases.ExportCircuit.
Module P := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Z := MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Theorem operands choices phase path te store sink lhs rhs w1 w2 :
 TE.vtyp lhs te = Fuint w1 -> TE.vtyp rhs te = Fuint w2 ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T lhs) (@Eref VarOrder.T rhs)) ->
 is_zero (Store.acc sink store) = false ->
 is_zero (Store.acc lhs store) = false /\ is_zero (Store.acc rhs store) = false.
Proof.
 move=> LeftType RightType Node Live.
 have [_ Word] := P.node_legacy choices phase path te store sink _ Node Logic.eq_refl.
 split.
 - case Zero:(is_zero (Store.acc lhs store)); last reflexivity.
   have Empty:is_zero (Store.acc sink store) = true.
   { rewrite Word. apply Z.zero_fit. rewrite LoExpressionFacts.value_binary !P.value_ref.
     exact (Z.zero_band_left _ _ _ _ Zero). }
   rewrite Empty in Live. discriminate.
 - case Zero:(is_zero (Store.acc rhs store)); last reflexivity.
   have Empty:is_zero (Store.acc sink store) = true.
   { rewrite Word. apply Z.zero_fit. rewrite LoExpressionFacts.value_binary !P.value_ref.
     cbn [LoFirrtl.type_of_fexpr]. rewrite LeftType RightType.
     exact (Z.zero_band_uint_right w1 w2 _ _ Zero). }
   rewrite Empty in Live. discriminate.
Qed.
Print Assumptions operands.
End NonzeroBand.
