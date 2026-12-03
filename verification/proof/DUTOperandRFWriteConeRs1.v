From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel DUTOperandRFBindings DUTOperandRFHoldConeRs1 LoExpressionFacts DUTAdd64Cone.
Module DUTOperandRFWriteConeRs1.
Module C := LoCircuit.LoCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module L := LoFirrtl.
Module Q := DUTOperandRFHoldConeRs1.DUTOperandRFHoldConeRs1.
Module B := DUTOperandRFBindings.DUTOperandRFBindings.
Lemma extract_low64 word : extract 63 0 word = low 64 word.
Proof.
 change (high 64 (low 64 word) = low 64 word).
 rewrite -{1}(size_low 64 word). exact (high_size _).
Qed.
Lemma value_extract_ref identifier store te :
 C.value (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T identifier)) store te =
 extract 63 0 (Store.acc identifier store).
Proof. reflexivity. Qed.
Lemma rs1_enabled_write_value choices phase path te store word :
 List.Forall (Q.node_equation choices phase path te store) Q.rs1_write_cone ->
 TE.vtyp (45960%num) te = Fuint 64 -> TE.vtyp (8027%num) te = Fuint 5 ->
 F.formal_value choices phase path (F.ConnectionBody (45960%num)) B.rs1_driver_body store te = Some word ->
 is_zero (Store.acc (8144%num) store) = true ->
 is_zero (Store.acc (8029%num) store) = false ->
 Store.acc (8027%num) store = from_nat 5 2 ->
 C.fit (Fuint 64) word = C.fit (Fuint 64) (Store.acc (8025%num) store).
Proof.
 move=> Equations RegisterType DestinationType Driver ResetDisabled WriteEnabled Destination.
 inversion Equations as [|a0 l0 E0 Tail0]; subst.
 inversion Tail0 as [|a1 l1 E1 Tail1]; subst.
 inversion Tail1 as [|a2 l2 E2 Tail2]; subst.
 inversion Tail2 as [|a3 l3 E3 Tail3]; subst.
 inversion Tail3 as [|a4 l4 E4 Tail4]; subst.
 have [T0 V0] := Q.node_legacy choices phase path te store _ _ E0 Logic.eq_refl.
 have [T1 V1] := Q.node_legacy choices phase path te store _ _ E1 Logic.eq_refl.
 have [T2 V2] := Q.node_legacy choices phase path te store _ _ E2 Logic.eq_refl.
 have [T3 V3] := Q.node_legacy choices phase path te store _ _ E3 Logic.eq_refl.
 have [T4 V4] := Q.node_legacy choices phase path te store _ _ E4 Logic.eq_refl.
 cbn [lo_module_0_stmt_16402 lo_module_0_stmt_16403 lo_module_0_stmt_16406
 lo_module_0_stmt_16438 lo_module_0_stmt_16514 L.type_of_fexpr] in T0,T1,T2,T3,T4.
 rewrite T0 in T1. rewrite T1 RegisterType in T2. rewrite T2 RegisterType in T3.
 have LowWidth : size (low 64 (Store.acc (8025%num) store)) = 64 by apply size_low.
 cbn [lo_module_0_stmt_16402] in V0.
 rewrite value_extract_ref extract_low64 in V0.
 change (Store.acc (46083%num) store = C.fit (Fuint 64) (low 64 (Store.acc (8025%num) store))) in V0.
 rewrite (dut_fit_at_width 64 _ LowWidth) in V0.
 cbn [lo_module_0_stmt_16403 L.type_of_fexpr] in V1. rewrite Q.value_ref in V1.
 rewrite T0 V0 in V1. rewrite (dut_fit_at_width 64 _ LowWidth) in V1.
 cbn [lo_module_0_stmt_16406] in V2.
 rewrite Q.value_mux in V2. cbn [L.type_of_fexpr] in V2.
 rewrite T1 RegisterType value_binary in V2.
 cbn [L.type_of_fexpr] in V2.
 rewrite DestinationType !Q.value_ref Destination in V2.
 change (Store.acc (46079%num) store = C.fit (Fuint 64) (zext 0 (Store.acc (46082%num) store))) in V2.
 rewrite zext0 V1 (dut_fit_at_width 64 _ LowWidth) in V2.
 cbn [lo_module_0_stmt_16438] in V3.
 rewrite Q.value_mux in V3. cbn [L.type_of_fexpr] in V3.
 rewrite T2 RegisterType !Q.value_ref WriteEnabled in V3.
 change (Store.acc (45958%num) store = C.fit (Fuint 64) (zext 0 (Store.acc (46079%num) store))) in V3.
 rewrite zext0 V2 (dut_fit_at_width 64 _ LowWidth) in V3.
 rewrite (F.invalid_free_value B.rs1_driver_body choices phase path (F.ConnectionBody (45960%num)) store te Logic.eq_refl) in Driver.
 inversion Driver; subst word. clear Driver.
 unfold B.rs1_driver_body. rewrite Q.value_mux. cbn [L.type_of_fexpr].
 rewrite T4 T3 !Q.value_ref ResetDisabled.
 change (C.fit (Fuint 64) (zext 0 (Store.acc (45958%num) store)) = C.fit (Fuint 64) (Store.acc (8025%num) store)).
 rewrite zext0 V3 (dut_fit_at_width 64 _ LowWidth). symmetry. apply dut_fit_uint_low.
Qed.
Print Assumptions rs1_enabled_write_value.
End DUTOperandRFWriteConeRs1.
