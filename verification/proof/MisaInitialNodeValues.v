From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel MisaInitialConstants ParameterizedRFTransitionCone LoExpressionFacts.
Module MisaInitialNodeValues.




Lemma dut_initial_from_nodes choices phase path te store :
 List.Forall (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_equation choices phase path te store) NutProof.MisaInitialConstants.MisaInitialConstants.dut_cone ->
 Store.acc (41986%num) store = Store.acc (41986%num) NutProof.MisaInitialConstants.MisaInitialConstants.dut_result.1.
Proof.
 move=> Equations.
 inversion Equations as [|a0 l0 E0 Tail0]; subst.
 inversion Tail0 as [|a1 l1 E1 Tail1]; subst.
 inversion Tail1 as [|a2 l2 E2 Tail2]; subst.
 inversion Tail2 as [|a3 l3 E3 Tail3]; subst.
 inversion Tail3 as [|a4 l4 E4 Tail4]; subst.
 inversion Tail4 as [|a5 l5 E5 Tail5]; subst.
 inversion Tail5 as [|a6 l6 E6 Tail6]; subst.
 inversion Tail6 as [|a7 l7 E7 Tail7]; subst.
 inversion Tail7 as [|a8 l8 E8 Tail8]; subst.
 inversion Tail8 as [|a9 l9 E9 Tail9]; subst.
 inversion Tail9 as [|a10 l10 E10 Tail10]; subst.
 inversion Tail10 as [|a11 l11 E11 Tail11]; subst.
 inversion Tail11 as [|a12 l12 E12 Tail12]; subst.
 inversion Tail12 as [|a13 l13 E13 Tail13]; subst.
 have [T0 V0] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E0 Logic.eq_refl.
 cbn [lo_module_0_stmt_18941 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T0, V0.
 cbn [firrtl.LoCircuit.LoCircuit.value firrtl.Firrtl_with_implicit_widths.LoFirrtl.eval_fexpr firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V0.
 change (TE.vtyp (44310%num) te = Fuint 64) in T0.
 change (Store.acc (44310%num) store = [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true]) in V0.
 have [T1 V1] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E1 Logic.eq_refl.
 cbn [lo_module_0_stmt_18942 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T1, V1.
 rewrite ?T0 in T1, V1.
 cbn [firrtl.LoCircuit.LoCircuit.value firrtl.Firrtl_with_implicit_widths.LoFirrtl.eval_fexpr firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V1.
 rewrite ?T0 ?V0 in V1.
 change (TE.vtyp (44321%num) te = Fuint 1) in T1.
 change (Store.acc (44321%num) store = [:: true]) in V1.
 have [T2 V2] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E2 Logic.eq_refl.
 cbn [lo_module_0_stmt_18943 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T2, V2.
 rewrite ?T0 ?T1 in T2, V2.
 rewrite value_binary in V2.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V2.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V2.
 rewrite ?T0 ?V0 ?T1 ?V1 in V2.
 change (TE.vtyp (44320%num) te = Fuint 1) in T2.
 change (Store.acc (44320%num) store = [:: true]) in V2.
 have [T3 V3] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E3 Logic.eq_refl.
 cbn [lo_module_0_stmt_18944 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T3, V3.
 rewrite ?T0 ?T1 ?T2 in T3, V3.
 cbn [firrtl.LoCircuit.LoCircuit.value firrtl.Firrtl_with_implicit_widths.LoFirrtl.eval_fexpr firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V3.
 rewrite ?T0 ?V0 ?T1 ?V1 ?T2 ?V2 in V3.
 change (TE.vtyp (44319%num) te = Fuint 19) in T3.
 change (Store.acc (44319%num) store = [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true]) in V3.
 have [T4 V4] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E4 Logic.eq_refl.
 cbn [lo_module_0_stmt_18945 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T4, V4.
 rewrite ?T0 ?T1 ?T2 ?T3 in T4, V4.
 rewrite value_binary in V4.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V4.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V4.
 rewrite ?T0 ?V0 ?T1 ?V1 ?T2 ?V2 ?T3 ?V3 in V4.
 change (TE.vtyp (44318%num) te = Fuint 19) in T4.
 change (Store.acc (44318%num) store = [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true]) in V4.
 have [T5 V5] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E5 Logic.eq_refl.
 cbn [lo_module_0_stmt_18946 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T5, V5.
 rewrite ?T0 ?T1 ?T2 ?T3 ?T4 in T5, V5.
 cbn [firrtl.LoCircuit.LoCircuit.value firrtl.Firrtl_with_implicit_widths.LoFirrtl.eval_fexpr firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V5.
 rewrite ?T0 ?V0 ?T1 ?V1 ?T2 ?V2 ?T3 ?V3 ?T4 ?V4 in V5.
 change (TE.vtyp (44317%num) te = Fuint 9) in T5.
 change (Store.acc (44317%num) store = [:: false; false; false; false; false; false; false; false; true]) in V5.
 have [T6 V6] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E6 Logic.eq_refl.
 cbn [lo_module_0_stmt_18947 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T6, V6.
 rewrite ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 in T6, V6.
 rewrite value_binary in V6.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V6.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V6.
 rewrite ?T0 ?V0 ?T1 ?V1 ?T2 ?V2 ?T3 ?V3 ?T4 ?V4 ?T5 ?V5 in V6.
 change (TE.vtyp (44316%num) te = Fuint 19) in T6.
 change (Store.acc (44316%num) store = [:: true; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; true]) in V6.
 have [T7 V7] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E7 Logic.eq_refl.
 cbn [lo_module_0_stmt_18948 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T7, V7.
 rewrite ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 in T7, V7.
 cbn [firrtl.LoCircuit.LoCircuit.value firrtl.Firrtl_with_implicit_widths.LoFirrtl.eval_fexpr firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V7.
 rewrite ?T0 ?V0 ?T1 ?V1 ?T2 ?V2 ?T3 ?V3 ?T4 ?V4 ?T5 ?V5 ?T6 ?V6 in V7.
 change (TE.vtyp (44315%num) te = Fuint 21) in T7.
 change (Store.acc (44315%num) store = [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true]) in V7.
 have [T8 V8] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E8 Logic.eq_refl.
 cbn [lo_module_0_stmt_18949 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T8, V8.
 rewrite ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 in T8, V8.
 rewrite value_binary in V8.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V8.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V8.
 rewrite ?T0 ?V0 ?T1 ?V1 ?T2 ?V2 ?T3 ?V3 ?T4 ?V4 ?T5 ?V5 ?T6 ?V6 ?T7 ?V7 in V8.
 change (TE.vtyp (44314%num) te = Fuint 21) in T8.
 change (Store.acc (44314%num) store = [:: true; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; true; false; true]) in V8.
 have [T9 V9] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E9 Logic.eq_refl.
 cbn [lo_module_0_stmt_18950 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T9, V9.
 rewrite ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 in T9, V9.
 cbn [firrtl.LoCircuit.LoCircuit.value firrtl.Firrtl_with_implicit_widths.LoFirrtl.eval_fexpr firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V9.
 rewrite ?T0 ?V0 ?T1 ?V1 ?T2 ?V2 ?T3 ?V3 ?T4 ?V4 ?T5 ?V5 ?T6 ?V6 ?T7 ?V7 ?T8 ?V8 in V9.
 change (TE.vtyp (44313%num) te = Fuint 13) in T9.
 change (Store.acc (44313%num) store = [:: false; false; false; false; false; false; false; false; false; false; false; false; true]) in V9.
 have [T10 V10] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E10 Logic.eq_refl.
 cbn [lo_module_0_stmt_18951 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T10, V10.
 rewrite ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 in T10, V10.
 rewrite value_binary in V10.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V10.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V10.
 rewrite ?T0 ?V0 ?T1 ?V1 ?T2 ?V2 ?T3 ?V3 ?T4 ?V4 ?T5 ?V5 ?T6 ?V6 ?T7 ?V7 ?T8 ?V8 ?T9 ?V9 in V10.
 change (TE.vtyp (44312%num) te = Fuint 21) in T10.
 change (Store.acc (44312%num) store = [:: true; false; false; false; false; false; false; false; true; false; false; false; true; false; false; false; false; false; true; false; true]) in V10.
 have [T11 V11] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E11 Logic.eq_refl.
 cbn [lo_module_0_stmt_18952 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T11, V11.
 rewrite ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 in T11, V11.
 cbn [firrtl.LoCircuit.LoCircuit.value firrtl.Firrtl_with_implicit_widths.LoFirrtl.eval_fexpr firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V11.
 rewrite ?T0 ?V0 ?T1 ?V1 ?T2 ?V2 ?T3 ?V3 ?T4 ?V4 ?T5 ?V5 ?T6 ?V6 ?T7 ?V7 ?T8 ?V8 ?T9 ?V9 ?T10 ?V10 in V11.
 change (TE.vtyp (44311%num) te = Fuint 3) in T11.
 change (Store.acc (44311%num) store = [:: false; false; true]) in V11.
 have [T12 V12] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E12 Logic.eq_refl.
 cbn [lo_module_0_stmt_18953 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T12, V12.
 rewrite ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?T11 in T12, V12.
 rewrite value_binary in V12.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V12.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V12.
 rewrite ?T0 ?V0 ?T1 ?V1 ?T2 ?V2 ?T3 ?V3 ?T4 ?V4 ?T5 ?V5 ?T6 ?V6 ?T7 ?V7 ?T8 ?V8 ?T9 ?V9 ?T10 ?V10 ?T11 ?V11 in V12.
 change (TE.vtyp (44309%num) te = Fuint 21) in T12.
 change (Store.acc (44309%num) store = [:: true; false; true; false; false; false; false; false; true; false; false; false; true; false; false; false; false; false; true; false; true]) in V12.
 have [T13 V13] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E13 Logic.eq_refl.
 cbn [lo_module_0_stmt_18954 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T13, V13.
 rewrite ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?T11 ?T12 in T13, V13.
 rewrite value_binary in V13.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V13.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V13.
 rewrite ?T0 ?V0 ?T1 ?V1 ?T2 ?V2 ?T3 ?V3 ?T4 ?V4 ?T5 ?V5 ?T6 ?V6 ?T7 ?V7 ?T8 ?V8 ?T9 ?V9 ?T10 ?V10 ?T11 ?V11 ?T12 ?V12 in V13.
 change (TE.vtyp (41986%num) te = Fuint 64) in T13.
 change (Store.acc (41986%num) store = [:: true; false; true; false; false; false; false; false; true; false; false; false; true; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true]) in V13.
 rewrite V13. vm_compute. reflexivity.
Qed.
Lemma reference_initial_from_nodes choices phase path te store :
 List.Forall (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_equation choices phase path te store) NutProof.MisaInitialConstants.MisaInitialConstants.reference_cone ->
 Store.acc (10149%num) store = Store.acc (10149%num) NutProof.MisaInitialConstants.MisaInitialConstants.reference_result.1.
Proof.
 move=> Equations.
 inversion Equations as [|a0 l0 E0 Tail0]; subst.
 inversion Tail0 as [|a1 l1 E1 Tail1]; subst.
 inversion Tail1 as [|a2 l2 E2 Tail2]; subst.
 inversion Tail2 as [|a3 l3 E3 Tail3]; subst.
 inversion Tail3 as [|a4 l4 E4 Tail4]; subst.
 inversion Tail4 as [|a5 l5 E5 Tail5]; subst.
 inversion Tail5 as [|a6 l6 E6 Tail6]; subst.
 inversion Tail6 as [|a7 l7 E7 Tail7]; subst.
 inversion Tail7 as [|a8 l8 E8 Tail8]; subst.
 inversion Tail8 as [|a9 l9 E9 Tail9]; subst.
 inversion Tail9 as [|a10 l10 E10 Tail10]; subst.
 inversion Tail10 as [|a11 l11 E11 Tail11]; subst.
 inversion Tail11 as [|a12 l12 E12 Tail12]; subst.
 inversion Tail12 as [|a13 l13 E13 Tail13]; subst.
 have [T0 V0] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E0 Logic.eq_refl.
 cbn [lo_module_0_stmt_54102 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T0, V0.
 cbn [firrtl.LoCircuit.LoCircuit.value firrtl.Firrtl_with_implicit_widths.LoFirrtl.eval_fexpr firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V0.
 change (TE.vtyp (10152%num) te = Fuint 64) in T0.
 change (Store.acc (10152%num) store = [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true]) in V0.
 have [T1 V1] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E1 Logic.eq_refl.
 cbn [lo_module_0_stmt_54103 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T1, V1.
 rewrite ?T0 in T1, V1.
 cbn [firrtl.LoCircuit.LoCircuit.value firrtl.Firrtl_with_implicit_widths.LoFirrtl.eval_fexpr firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V1.
 rewrite ?T0 ?V0 in V1.
 change (TE.vtyp (10163%num) te = Fuint 1) in T1.
 change (Store.acc (10163%num) store = [:: true]) in V1.
 have [T2 V2] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E2 Logic.eq_refl.
 cbn [lo_module_0_stmt_54104 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T2, V2.
 rewrite ?T0 ?T1 in T2, V2.
 rewrite value_binary in V2.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V2.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V2.
 rewrite ?T0 ?V0 ?T1 ?V1 in V2.
 change (TE.vtyp (10162%num) te = Fuint 1) in T2.
 change (Store.acc (10162%num) store = [:: true]) in V2.
 have [T3 V3] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E3 Logic.eq_refl.
 cbn [lo_module_0_stmt_54105 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T3, V3.
 rewrite ?T0 ?T1 ?T2 in T3, V3.
 cbn [firrtl.LoCircuit.LoCircuit.value firrtl.Firrtl_with_implicit_widths.LoFirrtl.eval_fexpr firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V3.
 rewrite ?T0 ?V0 ?T1 ?V1 ?T2 ?V2 in V3.
 change (TE.vtyp (10161%num) te = Fuint 9) in T3.
 change (Store.acc (10161%num) store = [:: false; false; false; false; false; false; false; false; true]) in V3.
 have [T4 V4] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E4 Logic.eq_refl.
 cbn [lo_module_0_stmt_54106 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T4, V4.
 rewrite ?T0 ?T1 ?T2 ?T3 in T4, V4.
 rewrite value_binary in V4.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V4.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V4.
 rewrite ?T0 ?V0 ?T1 ?V1 ?T2 ?V2 ?T3 ?V3 in V4.
 change (TE.vtyp (10160%num) te = Fuint 9) in T4.
 change (Store.acc (10160%num) store = [:: true; false; false; false; false; false; false; false; true]) in V4.
 have [T5 V5] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E5 Logic.eq_refl.
 cbn [lo_module_0_stmt_54107 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T5, V5.
 rewrite ?T0 ?T1 ?T2 ?T3 ?T4 in T5, V5.
 cbn [firrtl.LoCircuit.LoCircuit.value firrtl.Firrtl_with_implicit_widths.LoFirrtl.eval_fexpr firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V5.
 rewrite ?T0 ?V0 ?T1 ?V1 ?T2 ?V2 ?T3 ?V3 ?T4 ?V4 in V5.
 change (TE.vtyp (10159%num) te = Fuint 13) in T5.
 change (Store.acc (10159%num) store = [:: false; false; false; false; false; false; false; false; false; false; false; false; true]) in V5.
 have [T6 V6] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E6 Logic.eq_refl.
 cbn [lo_module_0_stmt_54108 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T6, V6.
 rewrite ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 in T6, V6.
 rewrite value_binary in V6.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V6.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V6.
 rewrite ?T0 ?V0 ?T1 ?V1 ?T2 ?V2 ?T3 ?V3 ?T4 ?V4 ?T5 ?V5 in V6.
 change (TE.vtyp (10158%num) te = Fuint 13) in T6.
 change (Store.acc (10158%num) store = [:: true; false; false; false; false; false; false; false; true; false; false; false; true]) in V6.
 have [T7 V7] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E7 Logic.eq_refl.
 cbn [lo_module_0_stmt_54109 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T7, V7.
 rewrite ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 in T7, V7.
 cbn [firrtl.LoCircuit.LoCircuit.value firrtl.Firrtl_with_implicit_widths.LoFirrtl.eval_fexpr firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V7.
 rewrite ?T0 ?V0 ?T1 ?V1 ?T2 ?V2 ?T3 ?V3 ?T4 ?V4 ?T5 ?V5 ?T6 ?V6 in V7.
 change (TE.vtyp (10157%num) te = Fuint 3) in T7.
 change (Store.acc (10157%num) store = [:: false; false; true]) in V7.
 have [T8 V8] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E8 Logic.eq_refl.
 cbn [lo_module_0_stmt_54110 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T8, V8.
 rewrite ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 in T8, V8.
 rewrite value_binary in V8.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V8.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V8.
 rewrite ?T0 ?V0 ?T1 ?V1 ?T2 ?V2 ?T3 ?V3 ?T4 ?V4 ?T5 ?V5 ?T6 ?V6 ?T7 ?V7 in V8.
 change (TE.vtyp (10156%num) te = Fuint 13) in T8.
 change (Store.acc (10156%num) store = [:: true; false; true; false; false; false; false; false; true; false; false; false; true]) in V8.
 have [T9 V9] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E9 Logic.eq_refl.
 cbn [lo_module_0_stmt_54111 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T9, V9.
 rewrite ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 in T9, V9.
 cbn [firrtl.LoCircuit.LoCircuit.value firrtl.Firrtl_with_implicit_widths.LoFirrtl.eval_fexpr firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V9.
 rewrite ?T0 ?V0 ?T1 ?V1 ?T2 ?V2 ?T3 ?V3 ?T4 ?V4 ?T5 ?V5 ?T6 ?V6 ?T7 ?V7 ?T8 ?V8 in V9.
 change (TE.vtyp (10155%num) te = Fuint 19) in T9.
 change (Store.acc (10155%num) store = [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true]) in V9.
 have [T10 V10] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E10 Logic.eq_refl.
 cbn [lo_module_0_stmt_54112 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T10, V10.
 rewrite ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 in T10, V10.
 rewrite value_binary in V10.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V10.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V10.
 rewrite ?T0 ?V0 ?T1 ?V1 ?T2 ?V2 ?T3 ?V3 ?T4 ?V4 ?T5 ?V5 ?T6 ?V6 ?T7 ?V7 ?T8 ?V8 ?T9 ?V9 in V10.
 change (TE.vtyp (10154%num) te = Fuint 19) in T10.
 change (Store.acc (10154%num) store = [:: true; false; true; false; false; false; false; false; true; false; false; false; true; false; false; false; false; false; true]) in V10.
 have [T11 V11] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E11 Logic.eq_refl.
 cbn [lo_module_0_stmt_54113 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T11, V11.
 rewrite ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 in T11, V11.
 cbn [firrtl.LoCircuit.LoCircuit.value firrtl.Firrtl_with_implicit_widths.LoFirrtl.eval_fexpr firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V11.
 rewrite ?T0 ?V0 ?T1 ?V1 ?T2 ?V2 ?T3 ?V3 ?T4 ?V4 ?T5 ?V5 ?T6 ?V6 ?T7 ?V7 ?T8 ?V8 ?T9 ?V9 ?T10 ?V10 in V11.
 change (TE.vtyp (10153%num) te = Fuint 21) in T11.
 change (Store.acc (10153%num) store = [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true]) in V11.
 have [T12 V12] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E12 Logic.eq_refl.
 cbn [lo_module_0_stmt_54114 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T12, V12.
 rewrite ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?T11 in T12, V12.
 rewrite value_binary in V12.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V12.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V12.
 rewrite ?T0 ?V0 ?T1 ?V1 ?T2 ?V2 ?T3 ?V3 ?T4 ?V4 ?T5 ?V5 ?T6 ?V6 ?T7 ?V7 ?T8 ?V8 ?T9 ?V9 ?T10 ?V10 ?T11 ?V11 in V12.
 change (TE.vtyp (10151%num) te = Fuint 21) in T12.
 change (Store.acc (10151%num) store = [:: true; false; true; false; false; false; false; false; true; false; false; false; true; false; false; false; false; false; true; false; true]) in V12.
 have [T13 V13] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E13 Logic.eq_refl.
 cbn [lo_module_0_stmt_54115 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T13, V13.
 rewrite ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?T11 ?T12 in T13, V13.
 rewrite value_binary in V13.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V13.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V13.
 rewrite ?T0 ?V0 ?T1 ?V1 ?T2 ?V2 ?T3 ?V3 ?T4 ?V4 ?T5 ?V5 ?T6 ?V6 ?T7 ?V7 ?T8 ?V8 ?T9 ?V9 ?T10 ?V10 ?T11 ?V11 ?T12 ?V12 in V13.
 change (TE.vtyp (10149%num) te = Fuint 64) in T13.
 change (Store.acc (10149%num) store = [:: true; false; true; false; false; false; false; false; true; false; false; false; true; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true]) in V13.
 rewrite V13. vm_compute. reflexivity.
Qed.
Lemma both_initial_values_equal choices phase path te store :
 List.Forall (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_equation choices phase path te store) NutProof.MisaInitialConstants.MisaInitialConstants.dut_cone ->
 List.Forall (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_equation choices phase path te store) NutProof.MisaInitialConstants.MisaInitialConstants.reference_cone ->
 Store.acc (41986%num) store = Store.acc (10149%num) store.
Proof.
 move=> DUT REF.
 rewrite (dut_initial_from_nodes choices phase path te store DUT).
 rewrite (reference_initial_from_nodes choices phase path te store REF).
 exact NutProof.MisaInitialConstants.MisaInitialConstants.initial_values_equal.
Qed.
Print Assumptions dut_initial_from_nodes.
Print Assumptions reference_initial_from_nodes.
Print Assumptions both_initial_values_equal.
End MisaInitialNodeValues.
