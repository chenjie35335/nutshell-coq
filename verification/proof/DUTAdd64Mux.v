From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTAdd64Cone.
Lemma add64_mux_false_64_65 choices phase path te store sink control left right :
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Emux VarOrder.T (@Eref VarOrder.T control) (@Eref VarOrder.T left) (@Eref VarOrder.T right)) ->
 TE.vtyp left te = Fuint 64 -> TE.vtyp right te = Fuint 65 ->
 Store.acc control store = [::false] -> size (Store.acc right store) = 65%nat ->
 Store.acc sink store = Store.acc right store.
Proof.
 move=> Equation LeftType RightType Control Width.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
 unfold DAC.value in Value.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.eval_fexpr] in Value.
 rewrite LeftType RightType Control in Value.
 cbn [DAC.L.mylListIn DAC.L.type_of_fexpr] in Value.
 rewrite LeftType RightType in Value.
 cbn in Value.
 rewrite zext0 in Value.
 change (Store.acc sink store = DAC.fit (Fuint 65) (Store.acc right store)) in Value.
 rewrite (dut_fit_at_width _ _ Width) in Value. exact Value.
Qed.
Print Assumptions add64_mux_false_64_65.
