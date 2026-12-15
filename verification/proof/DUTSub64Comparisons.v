From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel DUTAdd64Cone.
Lemma sub64_compare_1 choices phase path te store :
 TE.vtyp (45821%num) te = Fuint 4 ->
 Store.acc (45821%num) store = from_nat 4 8 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17039 ->
 Store.acc (45840%num) store = [::false].
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17039] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (45840%num) store = DAC.fit (Fuint 1)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 1) (TE.vtyp (45821%num) te)
 (from_nat 1 1) (Store.acc (45821%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Print Assumptions sub64_compare_1.
Lemma sub64_compare_2 choices phase path te store :
 TE.vtyp (45821%num) te = Fuint 4 ->
 Store.acc (45821%num) store = from_nat 4 8 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17041 ->
 Store.acc (45838%num) store = [::false].
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17041] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (45838%num) store = DAC.fit (Fuint 1)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 2) (TE.vtyp (45821%num) te)
 (from_nat 2 2) (Store.acc (45821%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Print Assumptions sub64_compare_2.
Lemma sub64_compare_3 choices phase path te store :
 TE.vtyp (45821%num) te = Fuint 4 ->
 Store.acc (45821%num) store = from_nat 4 8 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17043 ->
 Store.acc (45835%num) store = [::false].
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17043] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (45835%num) store = DAC.fit (Fuint 1)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 2) (TE.vtyp (45821%num) te)
 (from_nat 2 3) (Store.acc (45821%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Print Assumptions sub64_compare_3.
Lemma sub64_compare_4 choices phase path te store :
 TE.vtyp (45821%num) te = Fuint 4 ->
 Store.acc (45821%num) store = from_nat 4 8 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17045 ->
 Store.acc (45832%num) store = [::false].
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17045] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (45832%num) store = DAC.fit (Fuint 1)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 3) (TE.vtyp (45821%num) te)
 (from_nat 3 4) (Store.acc (45821%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Print Assumptions sub64_compare_4.
Lemma sub64_compare_5 choices phase path te store :
 TE.vtyp (45821%num) te = Fuint 4 ->
 Store.acc (45821%num) store = from_nat 4 8 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17047 ->
 Store.acc (45830%num) store = [::false].
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17047] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (45830%num) store = DAC.fit (Fuint 1)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 3) (TE.vtyp (45821%num) te)
 (from_nat 3 5) (Store.acc (45821%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Print Assumptions sub64_compare_5.
Lemma sub64_compare_6 choices phase path te store :
 TE.vtyp (45821%num) te = Fuint 4 ->
 Store.acc (45821%num) store = from_nat 4 8 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17049 ->
 Store.acc (45827%num) store = [::false].
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17049] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (45827%num) store = DAC.fit (Fuint 1)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 3) (TE.vtyp (45821%num) te)
 (from_nat 3 6) (Store.acc (45821%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Print Assumptions sub64_compare_6.
Lemma sub64_compare_7 choices phase path te store :
 TE.vtyp (45821%num) te = Fuint 4 ->
 Store.acc (45821%num) store = from_nat 4 8 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17051 ->
 Store.acc (45824%num) store = [::false].
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17051] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (45824%num) store = DAC.fit (Fuint 1)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 3) (TE.vtyp (45821%num) te)
 (from_nat 3 7) (Store.acc (45821%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Print Assumptions sub64_compare_7.
Lemma sub64_compare_13 choices phase path te store :
 TE.vtyp (45821%num) te = Fuint 4 ->
 Store.acc (45821%num) store = from_nat 4 8 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17053 ->
 Store.acc (45820%num) store = [::false].
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17053] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (45820%num) store = DAC.fit (Fuint 1)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 4) (TE.vtyp (45821%num) te)
 (from_nat 4 13) (Store.acc (45821%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Print Assumptions sub64_compare_13.
