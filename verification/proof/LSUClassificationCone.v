From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification.
From NutProof Require Import NutCoreModel LoExpressionFacts.







Definition lsu_generic_typed_node_equation choices phase path te s (st : firrtl.LoCircuit.LoCircuit.stmt) : Prop :=
  match st with
  | Snode sink body =>
      TE.vtyp sink te = firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr body te /\
      exists word,
        firrtl.LoFormalExpr.LoFormalExpr.formal_value choices phase path (firrtl.LoFormalExpr.LoFormalExpr.NodeBody sink) body s te = Some word /\
        Store.acc sink s = firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr body te) word
  | _ => False
  end.

Lemma lsu_generic_node_equation_legacy choices phase path te s sink body :
  lsu_generic_typed_node_equation choices phase path te s (@Snode VarOrder.T sink body) ->
  firrtl.LoFormalExpr.LoFormalExpr.invalid_free body = true ->
  TE.vtyp sink te = firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr body te /\
  Store.acc sink s = firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr body te) (firrtl.LoCircuit.LoCircuit.value body s te).
Proof.
  intros [NodeType [word [Value Sink]]] Free. split; [exact NodeType|].
  rewrite (firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value body choices phase path (firrtl.LoFormalExpr.LoFormalExpr.NodeBody sink) s te Free) in Value.
  inversion Value; subst word. exact Sink.
Qed.

Lemma lsu_generic_value_ref v s te :
  C.value (@Eref VarOrder.T v) s te = Store.acc v s.
Proof. reflexivity. Qed.

Lemma lsu_generic_value_literal t word s te :
  C.value (@Econst VarOrder.T t word) s te =
    match t with Fuint width => zext (width - size word) word
    | Fsint width => sext (width - size word) word | _ => word end.
Proof. reflexivity. Qed.


(* Exact generated dependency slice of backend_exu_lsu_assert_98.
   The valid frontier type is explicit; no classification or
   assertion premise is assumed. Runtime-to-frontier typing is separate; function values/types are arbitrary. *)
Definition lsu_cone_stmts : seq C.stmt :=
 [:: lo_module_0_stmt_17852; lo_module_0_stmt_17853; lo_module_0_stmt_17854; lo_module_0_stmt_17855; lo_module_0_stmt_17856; lo_module_0_stmt_17857; lo_module_0_stmt_17858; lo_module_0_stmt_17859; lo_module_0_stmt_17860; lo_module_0_stmt_17861; lo_module_0_stmt_17862; lo_module_0_stmt_17863; lo_module_0_stmt_17864; lo_module_0_stmt_17865; lo_module_0_stmt_17896; lo_module_0_stmt_17897; lo_module_0_stmt_17898; lo_module_0_stmt_17899; lo_module_0_stmt_17900; lo_module_0_stmt_17901; lo_module_0_stmt_17902].
Definition lsu_cone_positions : seq nat := [:: 17852;17853;17854;17855;17856;17857;17858;17859;17860;17861;17862;17863;17864;17865;17896;17897;17898;17899;17900;17901;17902].
Example lsu_cone_actual_ast :
 map (fun n => nth (@Sskip VarOrder.T) lo_module_0_stmts n) lsu_cone_positions = lsu_cone_stmts.
Proof. vm_compute. reflexivity. Qed.
Example lsu_original_predicate : lo_assert_98_predicate = @Eref VarOrder.T (44908%num).
Proof. reflexivity. Qed.
Definition lsu_cone_equations choices phase path te s :=
 List.Forall (lsu_generic_typed_node_equation choices phase path te s) lsu_cone_stmts.

Lemma lsu_fit_one word : firrtl.LoCircuit.LoCircuit.fit (Fuint 1) word = [::lsb word].
Proof.
 destruct word as [|bit tail]; [reflexivity|].
 cbn [firrtl.LoCircuit.LoCircuit.fit sizeof_fgtyp].
 have Width : (1 - size (bit :: tail) = 0)%nat.
 { change (1 - (size tail).+1 = 0)%nat. rewrite subSS sub0n. reflexivity. }
 rewrite Width zext0 take_cons take0. reflexivity.
Qed.
Lemma lsu_and_one word b :
 firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Band (Fuint 1) (Fuint 1) word [::b]) = [::lsb word && b].
Proof.
 rewrite lsu_fit_one. destruct word as [|a tail]; destruct b; reflexivity.
Qed.

Lemma lsu_classification_from_actual_driver_equations choices phase path te s :
 TE.vtyp (41573%num) te = Fuint 1 ->
 lsu_cone_equations choices phase path te s ->
 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr lo_assert_98_predicate te = Fuint 1 /\
 firrtl.LoFormalExpr.LoFormalExpr.formal_value choices phase path (firrtl.LoFormalExpr.LoFormalExpr.PropertyPredicate 98) lo_assert_98_predicate s te = Some [::true].
Proof.
 intros ValidType Equations.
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
 inversion Tail13 as [|a14 l14 E14 Tail14]; subst.
 inversion Tail14 as [|a15 l15 E15 Tail15]; subst.
 inversion Tail15 as [|a16 l16 E16 Tail16]; subst.
 inversion Tail16 as [|a17 l17 E17 Tail17]; subst.
 inversion Tail17 as [|a18 l18 E18 Tail18]; subst.
 inversion Tail18 as [|a19 l19 E19 Tail19]; subst.
 inversion Tail19 as [|a20 l20 E20 Tail20]; subst.
 pose proof (lsu_generic_node_equation_legacy choices phase path te s _ _ E0 Logic.eq_refl) as [T0 V0].
 pose proof (lsu_generic_node_equation_legacy choices phase path te s _ _ E1 Logic.eq_refl) as [T1 V1].
 pose proof (lsu_generic_node_equation_legacy choices phase path te s _ _ E2 Logic.eq_refl) as [T2 V2].
 pose proof (lsu_generic_node_equation_legacy choices phase path te s _ _ E3 Logic.eq_refl) as [T3 V3].
 pose proof (lsu_generic_node_equation_legacy choices phase path te s _ _ E4 Logic.eq_refl) as [T4 V4].
 pose proof (lsu_generic_node_equation_legacy choices phase path te s _ _ E5 Logic.eq_refl) as [T5 V5].
 pose proof (lsu_generic_node_equation_legacy choices phase path te s _ _ E6 Logic.eq_refl) as [T6 V6].
 pose proof (lsu_generic_node_equation_legacy choices phase path te s _ _ E7 Logic.eq_refl) as [T7 V7].
 pose proof (lsu_generic_node_equation_legacy choices phase path te s _ _ E8 Logic.eq_refl) as [T8 V8].
 pose proof (lsu_generic_node_equation_legacy choices phase path te s _ _ E9 Logic.eq_refl) as [T9 V9].
 pose proof (lsu_generic_node_equation_legacy choices phase path te s _ _ E10 Logic.eq_refl) as [T10 V10].
 pose proof (lsu_generic_node_equation_legacy choices phase path te s _ _ E11 Logic.eq_refl) as [T11 V11].
 pose proof (lsu_generic_node_equation_legacy choices phase path te s _ _ E12 Logic.eq_refl) as [T12 V12].
 pose proof (lsu_generic_node_equation_legacy choices phase path te s _ _ E13 Logic.eq_refl) as [T13 V13].
 pose proof (lsu_generic_node_equation_legacy choices phase path te s _ _ E14 Logic.eq_refl) as [T14 V14].
 pose proof (lsu_generic_node_equation_legacy choices phase path te s _ _ E15 Logic.eq_refl) as [T15 V15].
 pose proof (lsu_generic_node_equation_legacy choices phase path te s _ _ E16 Logic.eq_refl) as [T16 V16].
 pose proof (lsu_generic_node_equation_legacy choices phase path te s _ _ E17 Logic.eq_refl) as [T17 V17].
 pose proof (lsu_generic_node_equation_legacy choices phase path te s _ _ E18 Logic.eq_refl) as [T18 V18].
 pose proof (lsu_generic_node_equation_legacy choices phase path te s _ _ E19 Logic.eq_refl) as [T19 V19].
 pose proof (lsu_generic_node_equation_legacy choices phase path te s _ _ E20 Logic.eq_refl) as [T20 V20].
 cbn [lo_module_0_stmt_17852 lo_module_0_stmt_17853 lo_module_0_stmt_17854 lo_module_0_stmt_17855 lo_module_0_stmt_17856 lo_module_0_stmt_17857 lo_module_0_stmt_17858 lo_module_0_stmt_17859 lo_module_0_stmt_17860 lo_module_0_stmt_17861 lo_module_0_stmt_17862 lo_module_0_stmt_17863 lo_module_0_stmt_17864 lo_module_0_stmt_17865 lo_module_0_stmt_17896 lo_module_0_stmt_17897 lo_module_0_stmt_17898 lo_module_0_stmt_17899 lo_module_0_stmt_17900 lo_module_0_stmt_17901 lo_module_0_stmt_17902 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T0,T1,T2,T3,T4,T5,T6,T7,T8,T9,T10,T11,T12,T13,T14,T15,T16,T17,T18,T19,T20.
 rewrite ?ValidType  in T0.
 rewrite ?ValidType ?T0 in T1.
 rewrite ?ValidType ?T0 ?T1 in T2.
 rewrite ?ValidType ?T0 ?T1 ?T2 in T3.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 in T4.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 in T5.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 in T6.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 in T7.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 in T8.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 in T9.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 in T10.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 in T11.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?T11 in T12.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?T11 ?T12 in T13.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?T11 ?T12 ?T13 in T14.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?T11 ?T12 ?T13 ?T14 in T15.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?T11 ?T12 ?T13 ?T14 ?T15 in T16.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?T11 ?T12 ?T13 ?T14 ?T15 ?T16 in T17.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?T11 ?T12 ?T13 ?T14 ?T15 ?T16 ?T17 in T18.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?T11 ?T12 ?T13 ?T14 ?T15 ?T16 ?T17 ?T18 in T19.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?T11 ?T12 ?T13 ?T14 ?T15 ?T16 ?T17 ?T18 ?T19 in T20.
 split; [exact T20|].
 change (Some (Store.acc (44908%num) s) = Some [::true]). f_equal.
 cbn [lo_module_0_stmt_17852 lo_module_0_stmt_17853 lo_module_0_stmt_17854 lo_module_0_stmt_17855 lo_module_0_stmt_17856 lo_module_0_stmt_17857 lo_module_0_stmt_17858 lo_module_0_stmt_17859 lo_module_0_stmt_17860 lo_module_0_stmt_17861 lo_module_0_stmt_17862 lo_module_0_stmt_17863 lo_module_0_stmt_17864 lo_module_0_stmt_17865 lo_module_0_stmt_17896 lo_module_0_stmt_17897 lo_module_0_stmt_17898 lo_module_0_stmt_17899 lo_module_0_stmt_17900 lo_module_0_stmt_17901 lo_module_0_stmt_17902] in V0,V1,V2,V3,V4,V5,V6,V7,V8,V9,V10,V11,V12,V13,V14,V15,V16,V17,V18,V19,V20.
 rewrite value_binary in V1. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V1.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?T11 ?T12 ?T13 ?T14 ?T15 ?T16 ?T17 ?T18 ?T19 ?T20 ?lsu_generic_value_ref ?lsu_generic_value_literal in V1.
 rewrite value_binary in V3. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V3.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?T11 ?T12 ?T13 ?T14 ?T15 ?T16 ?T17 ?T18 ?T19 ?T20 ?lsu_generic_value_ref ?lsu_generic_value_literal in V3.
 rewrite value_binary in V4. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V4.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?T11 ?T12 ?T13 ?T14 ?T15 ?T16 ?T17 ?T18 ?T19 ?T20 ?lsu_generic_value_ref ?lsu_generic_value_literal in V4.
 rewrite value_binary in V5. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V5.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?T11 ?T12 ?T13 ?T14 ?T15 ?T16 ?T17 ?T18 ?T19 ?T20 ?lsu_generic_value_ref ?lsu_generic_value_literal in V5.
 rewrite value_binary in V6. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V6.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?T11 ?T12 ?T13 ?T14 ?T15 ?T16 ?T17 ?T18 ?T19 ?T20 ?lsu_generic_value_ref ?lsu_generic_value_literal in V6.
 rewrite value_binary in V7. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V7.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?T11 ?T12 ?T13 ?T14 ?T15 ?T16 ?T17 ?T18 ?T19 ?T20 ?lsu_generic_value_ref ?lsu_generic_value_literal in V7.
 rewrite value_binary in V8. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V8.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?T11 ?T12 ?T13 ?T14 ?T15 ?T16 ?T17 ?T18 ?T19 ?T20 ?lsu_generic_value_ref ?lsu_generic_value_literal in V8.
 rewrite value_binary in V9. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V9.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?T11 ?T12 ?T13 ?T14 ?T15 ?T16 ?T17 ?T18 ?T19 ?T20 ?lsu_generic_value_ref ?lsu_generic_value_literal in V9.
 rewrite value_binary in V10. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V10.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?T11 ?T12 ?T13 ?T14 ?T15 ?T16 ?T17 ?T18 ?T19 ?T20 ?lsu_generic_value_ref ?lsu_generic_value_literal in V10.
 rewrite value_binary in V11. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V11.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?T11 ?T12 ?T13 ?T14 ?T15 ?T16 ?T17 ?T18 ?T19 ?T20 ?lsu_generic_value_ref ?lsu_generic_value_literal in V11.
 rewrite value_binary in V12. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V12.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?T11 ?T12 ?T13 ?T14 ?T15 ?T16 ?T17 ?T18 ?T19 ?T20 ?lsu_generic_value_ref ?lsu_generic_value_literal in V12.
 rewrite value_binary in V13. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V13.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?T11 ?T12 ?T13 ?T14 ?T15 ?T16 ?T17 ?T18 ?T19 ?T20 ?lsu_generic_value_ref ?lsu_generic_value_literal in V13.
 rewrite value_binary in V14. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V14.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?T11 ?T12 ?T13 ?T14 ?T15 ?T16 ?T17 ?T18 ?T19 ?T20 ?lsu_generic_value_ref ?lsu_generic_value_literal in V14.
 rewrite value_binary in V15. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V15.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?T11 ?T12 ?T13 ?T14 ?T15 ?T16 ?T17 ?T18 ?T19 ?T20 ?lsu_generic_value_ref ?lsu_generic_value_literal in V15.
 rewrite value_binary in V16. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V16.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?T11 ?T12 ?T13 ?T14 ?T15 ?T16 ?T17 ?T18 ?T19 ?T20 ?lsu_generic_value_ref ?lsu_generic_value_literal in V16.
 rewrite value_binary in V17. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V17.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?T11 ?T12 ?T13 ?T14 ?T15 ?T16 ?T17 ?T18 ?T19 ?T20 ?lsu_generic_value_ref ?lsu_generic_value_literal in V17.
 rewrite value_binary in V18. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V18.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?T11 ?T12 ?T13 ?T14 ?T15 ?T16 ?T17 ?T18 ?T19 ?T20 ?lsu_generic_value_ref ?lsu_generic_value_literal in V18.
 rewrite value_binary in V19. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V19.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?T11 ?T12 ?T13 ?T14 ?T15 ?T16 ?T17 ?T18 ?T19 ?T20 ?lsu_generic_value_ref ?lsu_generic_value_literal in V19.
 rewrite value_binary in V20. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V20.
 rewrite ?ValidType ?T0 ?T1 ?T2 ?T3 ?T4 ?T5 ?T6 ?T7 ?T8 ?T9 ?T10 ?T11 ?T12 ?T13 ?T14 ?T15 ?T16 ?T17 ?T18 ?T19 ?T20 ?lsu_generic_value_ref ?lsu_generic_value_literal in V20.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V0,V2.
 rewrite !lsu_fit_one in V0,V2,V3,V6,V10,V12.
 cbn [size] in V3,V6,V10,V12.
 rewrite !subnn !zext0 in V3,V6,V10,V12.
 rewrite <- V0 in V2. rewrite <- V3 in V10. rewrite <- V6 in V12.
 rewrite V20 V18 V16 V15 V14 V19 V17 V11 V13 V9 V8 V7 V5 V4 V1 V2 V10 V12.
 rewrite !V0 !V3 !V6.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr].
 rewrite !lsu_and_one.
 destruct (lsb (Store.acc (41573%num) s));
 match type of V0 with _ = [::?a] => destruct a end;
 match type of V3 with _ = [::?a] => destruct a end;
 match type of V6 with _ = [::?a] => destruct a end;
 vm_compute; reflexivity.
Qed.

(* This certificate is independent of every frontier type. It is the exact
   seven-node checker pass, not yet a certificate of the full canonical pass. *)
Definition lsu_checker_stmts : seq C.stmt :=
 [::lo_module_0_stmt_17896;lo_module_0_stmt_17897;lo_module_0_stmt_17898;
    lo_module_0_stmt_17899;lo_module_0_stmt_17900;lo_module_0_stmt_17901;
    lo_module_0_stmt_17902].
Lemma lsu_type_lookup_add identifier sink typ te :
 TE.vtyp identifier (TE.add sink typ te) =
 if identifier == sink then typ else TE.vtyp identifier te.
Proof.
 case Same: (identifier == sink).
 - exact (TE.vtyp_add_eq Same).
 - apply TE.vtyp_add_neq. by rewrite Same.
Qed.
Lemma lsu_checker_pass_type te :
 TE.vtyp (44908%num) (firrtl.LoVerification.LoVerification.node_types lsu_checker_stmts te) = Fuint 1.
Proof.
 unfold firrtl.LoVerification.LoVerification.node_types, lsu_checker_stmts.
 cbn [List.fold_left lo_module_0_stmt_17896 lo_module_0_stmt_17897
  lo_module_0_stmt_17898 lo_module_0_stmt_17899 lo_module_0_stmt_17900
  lo_module_0_stmt_17901 lo_module_0_stmt_17902 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr].
 rewrite !lsu_type_lookup_add. vm_compute. reflexivity.
Qed.

Print Assumptions lsu_cone_actual_ast.
Print Assumptions lsu_classification_from_actual_driver_equations.
Print Assumptions lsu_checker_pass_type.
