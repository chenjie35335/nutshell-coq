From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTAdd64Cone.
Module DUTComparisonMuxHelpers.
Local Opaque DAC.pending DAC.type_env Store.acc.
Lemma mux_true_64_65 choices phase path te store sink control left right :
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Emux VarOrder.T (@Eref VarOrder.T control) (@Eref VarOrder.T left) (@Eref VarOrder.T right)) ->
 TE.vtyp left te = Fuint 64 -> TE.vtyp right te = Fuint 65 ->
 Store.acc control store = [::true] -> size (Store.acc left store) = 64%nat ->
 Store.acc sink store = zext 1(Store.acc left store).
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
 rewrite ?zext0 in Value.
 change (Store.acc sink store = DAC.fit (Fuint 65) (zext 1(Store.acc left store))) in Value.
 have Wide:size(zext 1(Store.acc left store))=65 by rewrite size_zext Width.
 rewrite(dut_fit_at_width _ _ Wide)in Value. exact Value.
Qed.
Lemma literal_eq choices phase path te store sink input constant_width constant_bits opcode expected:
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint constant_width)constant_bits)(@Eref VarOrder.T input)) ->
 TE.vtyp input te=Fuint 4 ->Store.acc input store=from_nat 4 opcode ->
 DAC.fit(Fuint 1)(firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op(Bcomp Beq)(Fuint constant_width)(Fuint 4)(zext(constant_width-size constant_bits)constant_bits)(from_nat 4 opcode))=[::expected] ->
 Store.acc sink store=[::expected].
Proof.
 move=>Equation Typ Selected Certificate.
 have[_ Value]:=dut_add64_node_legacy_value choices phase path te store _ _ Equation(Logic.eq_refl true).
 change(Store.acc sink store=DAC.fit(Fuint 1)(firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op(Bcomp Beq)(Fuint constant_width)(TE.vtyp input te)(zext(constant_width-size constant_bits)constant_bits)(Store.acc input store)))in Value.
 rewrite Typ Selected in Value. by rewrite Value Certificate.
Qed.
Lemma function_slice choices phase path te store sink input hi lo opcode expected:
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Eprim_unop VarOrder.T(Uextr hi lo)(@Eref VarOrder.T input)) ->
 TE.vtyp input te=Fuint 7 ->Store.acc input store=from_nat 7 opcode ->
 DAC.fit(Fuint(hi-lo+1))(firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op(Uextr hi lo)(Fuint 7)(from_nat 7 opcode))=expected ->
 Store.acc sink store=expected.
Proof.
 move=>Equation Typ Selected Certificate.
 have[_ Value]:=dut_add64_node_legacy_value choices phase path te store _ _ Equation(Logic.eq_refl true).
 change(Store.acc sink store=DAC.fit(Fuint(hi-lo+1))(firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op(Uextr hi lo)(TE.vtyp input te)(Store.acc input store)))in Value.
 rewrite Typ Selected in Value. by rewrite Value Certificate.
Qed.
Lemma cat_bit choices phase path te store sink input bit:
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Eprim_binop VarOrder.T Bcat(@Econst VarOrder.T(Fuint 63)(zeros 63))(@Eref VarOrder.T input)) ->
 TE.vtyp input te=Fuint 1 ->Store.acc input store=[::bit] ->
 Store.acc sink store=zext 63[::bit].
Proof.
 move=>Equation Typ Bit.
 have[T Value]:=dut_add64_node_legacy_value choices phase path te store _ _ Equation(Logic.eq_refl true).
 rewrite -T in Value. cbn[firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr]in T. rewrite Typ in T.
 change(TE.vtyp sink te=Fuint 64)in T. rewrite T in Value.
 change(Store.acc sink store=DAC.fit(Fuint 64)(firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Bcat(Fuint 63)(TE.vtyp input te)(zeros 63)(Store.acc input store)))in Value.
 rewrite Typ Bit in Value. rewrite Value. by case bit.
Qed.
End DUTComparisonMuxHelpers.
