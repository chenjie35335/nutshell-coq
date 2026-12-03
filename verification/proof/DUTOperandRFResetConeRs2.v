(* Candidate proof source: deliberately not compiled by its author. *)
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel DUTOperandRFBindings DUTOperandRFHoldConeRs2.
Module DUTOperandRFResetConeRs2.
Module C := LoCircuit.LoCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module L := LoFirrtl.
Module Q := DUTOperandRFHoldConeRs2.DUTOperandRFHoldConeRs2.
Module B := DUTOperandRFBindings.DUTOperandRFBindings.

(* Reset selects the actual zero node, independently of RF contents and all write inputs. *)
Lemma rs2_reset_value choices phase path te store word :
 List.Forall (Q.node_equation choices phase path te store) Q.rs2_write_cone ->
 TE.vtyp (45957%num) te = Fuint 64 ->
 F.formal_value choices phase path (F.ConnectionBody (45957%num)) B.rs2_driver_body store te = Some word ->
 is_zero (Store.acc (8144%num) store) = false ->
 C.fit (Fuint 64) word = from_nat 64 0.
Proof.
 move=> Equations RegisterType Driver ResetEnabled.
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
 cbn [lo_module_0_stmt_16402 lo_module_0_stmt_16403 lo_module_0_stmt_16407
 lo_module_0_stmt_16439 lo_module_0_stmt_16515 L.type_of_fexpr] in T0,T1,T2,T3,T4.
 rewrite T0 in T1. rewrite T1 RegisterType in T2. rewrite T2 RegisterType in T3.
 change (Store.acc (45956%num) store = from_nat 64 0) in V4.
 rewrite (F.invalid_free_value B.rs2_driver_body choices phase path (F.ConnectionBody (45957%num)) store te Logic.eq_refl) in Driver.
 inversion Driver; subst word. clear Driver.
 unfold B.rs2_driver_body. rewrite Q.value_mux. cbn [L.type_of_fexpr].
 rewrite T4 T3 !Q.value_ref ResetEnabled.
 change (C.fit (Fuint 64) (zext 0 (Store.acc (45956%num) store)) = from_nat 64 0).
 rewrite zext0 V4. reflexivity.
Qed.
Print Assumptions rs2_reset_value.
End DUTOperandRFResetConeRs2.
