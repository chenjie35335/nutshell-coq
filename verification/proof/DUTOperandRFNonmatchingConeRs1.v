(* Candidate proof source: deliberately not compiled by its author. *)
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel DUTOperandRFBindings DUTOperandRFHoldConeRs1 LoExpressionFacts DUTAdd64Cone.
Module DUTOperandRFNonmatchingConeRs1.
Module C := LoCircuit.LoCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module L := LoFirrtl.
Module Q := DUTOperandRFHoldConeRs1.DUTOperandRFHoldConeRs1.
Module B := DUTOperandRFBindings.DUTOperandRFBindings.

(* The comparator zero-extends its two-bit literal to the actual five-bit destination. *)
Lemma destination_comparison_false destination :
 size destination = 5 -> destination <> from_nat 5 2 ->
 L.ebinop_op (Bcomp Beq) (Fuint 2) (Fuint 5) [::false; true] destination = [::false].
Proof.
 move=> Width Different.
 cbn [L.ebinop_op L.binop_bcmp]. rewrite Width.
 change ([::(from_nat 5 2 == zext 0 destination)] = [::false]).
 rewrite zext0.
 case Eq: (from_nat 5 2 == destination); last reflexivity.
 exfalso. apply Different. move/eqP: Eq => Eq. symmetry. exact Eq.
Qed.

Lemma rs1_different_destination_holds choices phase path te store word :
 List.Forall (Q.node_equation choices phase path te store) Q.rs1_write_cone ->
 TE.vtyp (45960%num) te = Fuint 64 -> size (Store.acc (45960%num) store) = 64 ->
 F.formal_value choices phase path (F.ConnectionBody (45960%num)) B.rs1_driver_body store te = Some word ->
 is_zero (Store.acc (8144%num) store) = true ->
 TE.vtyp (8027%num) te = Fuint 5 ->
 size (Store.acc (8027%num) store) = 5 ->
 Store.acc (8027%num) store <> from_nat 5 2 ->
 C.fit (Fuint 64) word = Store.acc (45960%num) store.
Proof.
 move=> Equations RegisterType RegisterWidth Driver ResetDisabled DestinationType DestinationWidth Different.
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
 rewrite (F.invalid_free_value B.rs1_driver_body choices phase path (F.ConnectionBody (45960%num)) store te Logic.eq_refl) in Driver.
 inversion Driver; subst word. clear Driver.
 cbn [lo_module_0_stmt_16406] in V2.
 rewrite Q.value_mux in V2. cbn [L.type_of_fexpr] in V2.
 rewrite T1 RegisterType value_binary in V2.
 cbn [L.type_of_fexpr] in V2.
 rewrite DestinationType !Q.value_ref in V2.
 rewrite (destination_comparison_false _ DestinationWidth Different) in V2.
 change (Store.acc (46079%num) store = C.fit (Fuint 64) (zext 0 (Store.acc (45960%num) store))) in V2.
 rewrite zext0 (dut_fit_at_width 64 _ RegisterWidth) in V2.
 cbn [lo_module_0_stmt_16438] in V3.
 rewrite Q.value_mux in V3. cbn [L.type_of_fexpr] in V3.
 rewrite T2 RegisterType !Q.value_ref V2 in V3.
 have Held : Store.acc (45958%num) store = Store.acc (45960%num) store.
 { case: (is_zero (Store.acc (8029%num) store)) in V3;
     change (Store.acc (45958%num) store = C.fit (Fuint 64) (zext 0 (Store.acc (45960%num) store))) in V3;
     rewrite zext0 (dut_fit_at_width 64 _ RegisterWidth) in V3; exact V3. }
 unfold B.rs1_driver_body. rewrite Q.value_mux. cbn [L.type_of_fexpr].
 rewrite T4 T3 !Q.value_ref ResetDisabled.
 change (C.fit (Fuint 64) (zext 0 (Store.acc (45958%num) store)) = Store.acc (45960%num) store).
 rewrite zext0.
 rewrite Held. exact (dut_fit_at_width 64 _ RegisterWidth).
Qed.
Print Assumptions rs1_different_destination_holds.
End DUTOperandRFNonmatchingConeRs1.
