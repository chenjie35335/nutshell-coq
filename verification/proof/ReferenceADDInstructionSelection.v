From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel DUTAdd64Cone.
Ltac normalize_instruction_rhs H :=
 lazymatch type of H with ?lhs = ?rhs =>
 let value := eval vm_compute in rhs in change (lhs = value) in H end.
Theorem reference_add_instruction_selection choices phase path te store :
 TE.vtyp (9773%num) te = Fuint 32 ->
 Store.acc (9773%num) store = from_nat 32 3211443 ->
 Store.acc (9772%num) store = [::true] ->
 Store.acc (41233%num) store = [::true] ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_22947 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_22948 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_22949 ->
 Store.acc (14936%num) store = from_nat 32 3211443.
Proof.
 move=> T9773 V9773 Valid Accept E0 E1 E2.
 have [T41232 V41232] := dut_add64_node_legacy_value choices phase path te store _ _ E0 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T41232. rewrite ?T9773 in T41232. normalize_instruction_rhs T41232.
 cbn [DAL.type_of_fexpr] in V41232. unfold DAC.value in V41232.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V41232.
 rewrite ?Valid ?Accept ?T9773 ?V9773 in V41232. normalize_instruction_rhs V41232.
 have [T41231 V41231] := dut_add64_node_legacy_value choices phase path te store _ _ E1 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T41231. rewrite ?T41232 in T41231. normalize_instruction_rhs T41231.
 cbn [DAL.type_of_fexpr] in V41231. unfold DAC.value in V41231.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V41231.
 rewrite ?Valid ?Accept ?T41232 ?V41232 in V41231. normalize_instruction_rhs V41231.
 have [T14936 V14936] := dut_add64_node_legacy_value choices phase path te store _ _ E2 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T14936. rewrite ?T41231 in T14936. normalize_instruction_rhs T14936.
 cbn [DAL.type_of_fexpr] in V14936. unfold DAC.value in V14936.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V14936.
 rewrite ?Valid ?Accept ?T41231 ?V41231 in V14936. normalize_instruction_rhs V14936.
 exact V14936.
Qed.
Print Assumptions reference_add_instruction_selection.
