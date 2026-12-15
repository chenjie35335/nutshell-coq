From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel DUTAdd64Cone.
Lemma add64_select_opcode choices phase path te store :
 TE.vtyp (41617%num) te = Fuint 7 ->
 Store.acc (41617%num) store = from_nat 7 64 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17028 ->
 Store.acc (45821%num) store = from_nat 4 0.
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17028] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (45821%num) store = DAC.fit (Fuint 4)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op (Uextr 3 0) (TE.vtyp (41617%num) te) (Store.acc (41617%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Print Assumptions add64_select_opcode.
Lemma add64_select_word choices phase path te store :
 TE.vtyp (41617%num) te = Fuint 7 ->
 Store.acc (41617%num) store = from_nat 7 64 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17055 ->
 Store.acc (45813%num) store = from_nat 1 0.
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17055] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (45813%num) store = DAC.fit (Fuint 1)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op (Uextr 5 5) (TE.vtyp (41617%num) te) (Store.acc (41617%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Print Assumptions add64_select_word.
Lemma add64_select_branch choices phase path te store :
 TE.vtyp (41617%num) te = Fuint 7 ->
 Store.acc (41617%num) store = from_nat 7 64 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_17066 ->
 Store.acc (45637%num) store = from_nat 1 0.
Proof.
 move=> Typ Selected Equation.
 cbn [dut_add64_node_equation lo_module_0_stmt_17066] in Equation.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 change (Store.acc (45637%num) store = DAC.fit (Fuint 1)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op (Uextr 4 4) (TE.vtyp (41617%num) te) (Store.acc (41617%num) store))) in Value.
 rewrite Typ Selected in Value. exact Value.
Qed.
Print Assumptions add64_select_branch.
