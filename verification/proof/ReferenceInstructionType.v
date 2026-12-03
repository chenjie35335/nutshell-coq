From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel DUTAdd64Cone.
Lemma reference_instruction_type choices phase path te store :
 TE.vtyp (9773%num) te = Fuint 32 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_22947 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_22948 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_22949 ->
 TE.vtyp (14936%num) te = Fuint 32.
Proof.
 move=> Input E0 E1 E2.
 have T0 := proj1 E0. cbn [DAL.type_of_fexpr] in T0. rewrite Input in T0.
 have T1 := proj1 E1. cbn [DAL.type_of_fexpr] in T1. rewrite T0 in T1.
 have T2 := proj1 E2. cbn [DAL.type_of_fexpr] in T2. by rewrite T1 in T2.
Qed.
Print Assumptions reference_instruction_type.
