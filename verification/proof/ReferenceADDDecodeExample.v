From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel DUTAdd64Cone.
Ltac ref_add_normalize_rhs H :=
 lazymatch type of H with ?left = ?right =>
 let reduced := eval vm_compute in right in change (left = reduced) in H end.
Theorem reference_add_x1_x2_x3_decode choices phase path te store :
 TE.vtyp (14936%num) te = Fuint 32 ->
 Store.acc (14936%num) store = from_nat 32 3211443 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_24233 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_24234 ->
 Store.acc (33834%num) store = [::true].
Proof.
 move=> T14936 V14936 E40375 E33834.
 have [T40375 V40375] := dut_add64_node_legacy_value choices phase path te store _ _ E40375 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T40375. rewrite ?T14936 in T40375. ref_add_normalize_rhs T40375.
 cbn [DAL.type_of_fexpr] in V40375. unfold DAC.value in V40375.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V40375.
 rewrite ?T14936 ?V14936 in V40375. ref_add_normalize_rhs V40375.
 have [T33834 V33834] := dut_add64_node_legacy_value choices phase path te store _ _ E33834 (Logic.eq_refl true).
 cbn [DAL.type_of_fexpr] in T33834. rewrite ?T40375 in T33834. ref_add_normalize_rhs T33834.
 cbn [DAL.type_of_fexpr] in V33834. unfold DAC.value in V33834.
 cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V33834.
 rewrite ?T40375 ?V40375 in V33834. ref_add_normalize_rhs V33834.
 exact V33834.
Qed.
Print Assumptions reference_add_x1_x2_x3_decode.
