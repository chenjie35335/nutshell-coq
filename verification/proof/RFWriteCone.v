From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel RFBindings LoExpressionFacts DUTAdd64Cone.
Module RFWriteCone.




Import RFBindings.RFBindings.
Definition rf1_write_cone : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_16402;lo_module_0_stmt_16403;
 lo_module_0_stmt_16405;lo_module_0_stmt_16437;lo_module_0_stmt_16513].
Definition node_equation choices phase path te store (st:firrtl.LoCircuit.LoCircuit.stmt) : Prop :=
 match st with Snode sink body => firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink body | _ => False end.
Lemma node_legacy choices phase path te store sink body :
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink body -> firrtl.LoFormalExpr.LoFormalExpr.invalid_free body = true ->
 TE.vtyp sink te = firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr body te /\
 Store.acc sink store = firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr body te) (firrtl.LoCircuit.LoCircuit.value body store te).
Proof.
 move=> [Typ [word [Value Sink]]] Free. split; first exact Typ.
 rewrite (firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value _ choices phase path (firrtl.LoFormalExpr.LoFormalExpr.NodeBody sink) store te Free) in Value.
 inversion Value; subst word. exact Sink.
Qed.
Lemma value_mux condition left right store te :
 firrtl.LoCircuit.LoCircuit.value (@Emux VarOrder.T condition left right) store te =
 match firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr left te,firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr right te with
 | Fuint a,Fuint b => if ~~is_zero(firrtl.LoCircuit.LoCircuit.value condition store te)
   then zext (Nat.max a b-a) (firrtl.LoCircuit.LoCircuit.value left store te)
   else zext (Nat.max a b-b) (firrtl.LoCircuit.LoCircuit.value right store te)
 | Fsint a,Fsint b => if ~~is_zero(firrtl.LoCircuit.LoCircuit.value condition store te)
   then sext (Nat.max a b-a) (firrtl.LoCircuit.LoCircuit.value left store te)
   else sext (Nat.max a b-b) (firrtl.LoCircuit.LoCircuit.value right store te)
 | _,_ => [::] end.
Proof.
 unfold firrtl.LoCircuit.LoCircuit.value. simpl.
 destruct (expression_without_memory_preserves_register_store condition Store.empty store te) as [cv EC].
 destruct (expression_without_memory_preserves_register_store left Store.empty store te) as [lv EL].
 destruct (expression_without_memory_preserves_register_store right Store.empty store te) as [rv ER].
 rewrite EC EL ER. destruct (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr left te); destruct (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr right te); reflexivity.
Qed.
Lemma value_ref identifier store te : firrtl.LoCircuit.LoCircuit.value (@Eref VarOrder.T identifier) store te = Store.acc identifier store.
Proof. reflexivity. Qed.
Lemma rf1_disabled_write_holds choices phase path te store word :
 List.Forall (node_equation choices phase path te store) rf1_write_cone ->
 TE.vtyp rf1_id te = Fuint 64 -> size (Store.acc rf1_id store) = 64 ->
 firrtl.LoFormalExpr.LoFormalExpr.formal_value choices phase path (firrtl.LoFormalExpr.LoFormalExpr.ConnectionBody rf1_id) rf1_driver_body store te = Some word ->
 is_zero (Store.acc (8144%num) store) = true ->
 is_zero (Store.acc (8029%num) store) = true ->
 firrtl.LoCircuit.LoCircuit.fit (Fuint 64) word = Store.acc rf1_id store.
Proof.
 move=> Equations RegisterType RegisterWidth Driver ResetDisabled WriteDisabled.
 inversion Equations as [|a0 l0 E0 Tail0]; subst.
 inversion Tail0 as [|a1 l1 E1 Tail1]; subst.
 inversion Tail1 as [|a2 l2 E2 Tail2]; subst.
 inversion Tail2 as [|a3 l3 E3 Tail3]; subst.
 inversion Tail3 as [|a4 l4 E4 Tail4]; subst.
 have [T0 V0] := node_legacy choices phase path te store _ _ E0 Logic.eq_refl.
 have [T1 V1] := node_legacy choices phase path te store _ _ E1 Logic.eq_refl.
 have [T2 V2] := node_legacy choices phase path te store _ _ E2 Logic.eq_refl.
 have [T3 V3] := node_legacy choices phase path te store _ _ E3 Logic.eq_refl.
 have [T4 V4] := node_legacy choices phase path te store _ _ E4 Logic.eq_refl.
 cbn [lo_module_0_stmt_16402 lo_module_0_stmt_16403 lo_module_0_stmt_16405
 lo_module_0_stmt_16437 lo_module_0_stmt_16513 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T0,T1,T2,T3,T4.
 rewrite T0 in T1. rewrite T1 RegisterType in T2. rewrite T2 RegisterType in T3.
 rewrite (firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value rf1_driver_body choices phase path (firrtl.LoFormalExpr.LoFormalExpr.ConnectionBody rf1_id) store te Logic.eq_refl) in Driver.
 inversion Driver; subst word. clear Driver.
 cbn [lo_module_0_stmt_16437] in V3.
 rewrite value_mux in V3. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V3.
 rewrite T2 RegisterType !value_ref WriteDisabled in V3.
 change (Store.acc (45961%num) store = firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (zext 0 (Store.acc rf1_id store))) in V3.
 rewrite zext0 in V3.
 rewrite (dut_fit_at_width 64 _ RegisterWidth) in V3.
 unfold rf1_driver_body. rewrite value_mux. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr].
 rewrite T4 T3 !value_ref ResetDisabled.
 change (firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (zext 0 (Store.acc (45961%num) store)) = Store.acc rf1_id store).
 rewrite zext0.
 rewrite V3. exact (dut_fit_at_width 64 _ RegisterWidth).
Qed.
Print Assumptions rf1_disabled_write_holds.
End RFWriteCone.
