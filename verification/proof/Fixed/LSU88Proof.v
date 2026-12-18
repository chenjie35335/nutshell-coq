From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoVerification LoFormalExpr LoFormalVerification LoFormalCircuit
  LoFormalNodeEquations LoFormalSnapshots.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoRunObservation LoRootInstances LoExpressionFacts.
From NutFixed Require Import UpdatedStatic ResetExecution ALU89Proof.
From NutProof Require X0ConnectionEquations.

(* UnpipelinedLSU.scala:167 checks that the AMO, LR and SC request
   classifications cannot all hold. The proof uses the original predicate
   and does not require a restriction on the function input. *)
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

(* Exact generated dependency slice of backend_exu_lsu_assert_88.
   The valid frontier type is explicit; no classification or
   assertion premise is assumed. Runtime-to-frontier typing is separate; function values/types are arbitrary. *)
Definition lsu_cone_stmts : seq C.stmt :=
 [:: lo_module_0_stmt_18305; lo_module_0_stmt_18306; lo_module_0_stmt_18307; lo_module_0_stmt_18308; lo_module_0_stmt_18309; lo_module_0_stmt_18310; lo_module_0_stmt_18311; lo_module_0_stmt_18312; lo_module_0_stmt_18313; lo_module_0_stmt_18314; lo_module_0_stmt_18315; lo_module_0_stmt_18316; lo_module_0_stmt_18317; lo_module_0_stmt_18318; lo_module_0_stmt_18349; lo_module_0_stmt_18350; lo_module_0_stmt_18351; lo_module_0_stmt_18352; lo_module_0_stmt_18353; lo_module_0_stmt_18354; lo_module_0_stmt_18355].
Definition lsu_cone_positions : seq nat := [:: 18305;18306;18307;18308;18309;18310;18311;18312;18313;18314;18315;18316;18317;18318;18349;18350;18351;18352;18353;18354;18355].
Example lsu_cone_actual_ast :
 map (fun n => nth (@Sskip VarOrder.T) lo_module_0_stmts n) lsu_cone_positions = lsu_cone_stmts.
Proof. vm_compute. reflexivity. Qed.
Example lsu_original_predicate : lo_assert_88_predicate = @Eref VarOrder.T (80123%num).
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
 TE.vtyp (76071%num) te = Fuint 1 ->
 lsu_cone_equations choices phase path te s ->
 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr lo_assert_88_predicate te = Fuint 1 /\
 firrtl.LoFormalExpr.LoFormalExpr.formal_value choices phase path (firrtl.LoFormalExpr.LoFormalExpr.PropertyPredicate 88) lo_assert_88_predicate s te = Some [::true].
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
 cbn [lo_module_0_stmt_18305 lo_module_0_stmt_18306 lo_module_0_stmt_18307 lo_module_0_stmt_18308 lo_module_0_stmt_18309 lo_module_0_stmt_18310 lo_module_0_stmt_18311 lo_module_0_stmt_18312 lo_module_0_stmt_18313 lo_module_0_stmt_18314 lo_module_0_stmt_18315 lo_module_0_stmt_18316 lo_module_0_stmt_18317 lo_module_0_stmt_18318 lo_module_0_stmt_18349 lo_module_0_stmt_18350 lo_module_0_stmt_18351 lo_module_0_stmt_18352 lo_module_0_stmt_18353 lo_module_0_stmt_18354 lo_module_0_stmt_18355 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T0,T1,T2,T3,T4,T5,T6,T7,T8,T9,T10,T11,T12,T13,T14,T15,T16,T17,T18,T19,T20.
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
 change (Some (Store.acc (80123%num) s) = Some [::true]). f_equal.
 cbn [lo_module_0_stmt_18305 lo_module_0_stmt_18306 lo_module_0_stmt_18307 lo_module_0_stmt_18308 lo_module_0_stmt_18309 lo_module_0_stmt_18310 lo_module_0_stmt_18311 lo_module_0_stmt_18312 lo_module_0_stmt_18313 lo_module_0_stmt_18314 lo_module_0_stmt_18315 lo_module_0_stmt_18316 lo_module_0_stmt_18317 lo_module_0_stmt_18318 lo_module_0_stmt_18349 lo_module_0_stmt_18350 lo_module_0_stmt_18351 lo_module_0_stmt_18352 lo_module_0_stmt_18353 lo_module_0_stmt_18354 lo_module_0_stmt_18355] in V0,V1,V2,V3,V4,V5,V6,V7,V8,V9,V10,V11,V12,V13,V14,V15,V16,V17,V18,V19,V20.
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
 destruct (lsb (Store.acc (76071%num) s));
 match type of V0 with _ = [::?a] => destruct a end;
 match type of V3 with _ = [::?a] => destruct a end;
 match type of V6 with _ = [::?a] => destruct a end;
 vm_compute; reflexivity.
Qed.

(* The checker computes the predicate type in the last seven nodes. *)
Definition lsu_checker_stmts : seq C.stmt :=
 [::lo_module_0_stmt_18349;lo_module_0_stmt_18350;lo_module_0_stmt_18351;
    lo_module_0_stmt_18352;lo_module_0_stmt_18353;lo_module_0_stmt_18354;
    lo_module_0_stmt_18355].
Lemma lsu_checker_pass_type te :
 TE.vtyp (80123%num) (firrtl.LoVerification.LoVerification.node_types lsu_checker_stmts te) = Fuint 1.
Proof.
 unfold firrtl.LoVerification.LoVerification.node_types, lsu_checker_stmts.
 cbn [List.fold_left lo_module_0_stmt_18349 lo_module_0_stmt_18350
  lo_module_0_stmt_18351 lo_module_0_stmt_18352 lo_module_0_stmt_18353
  lo_module_0_stmt_18354 lo_module_0_stmt_18355 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr].
 rewrite !type_lookup_add. vm_compute. reflexivity.
Qed.

Definition lsu_type_prefix := take 18349 lo_module_0_stmts.
Definition lsu_type_suffix := drop 7 (drop 18349 lo_module_0_stmts).
Lemma lsu_slice : take 7 (drop 18349 lo_module_0_stmts) = lsu_checker_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma lsu_type_actual_list_split :
  lo_module_0_stmts = lsu_type_prefix ++ lsu_checker_stmts ++ lsu_type_suffix.
Proof.
  unfold lsu_type_prefix, lsu_type_suffix.
  by rewrite -lsu_slice !cat_take_drop.
Qed.
Lemma lsu_type_suffix_outside :
  all (type_node_outside (80123%num)) lsu_type_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lsu_type_one_pass te : TE.vtyp (80123%num) (firrtl.LoVerification.LoVerification.node_types lo_module_0_stmts te) = Fuint 1.
Proof.
 rewrite lsu_type_actual_list_split (node_types_append lsu_type_prefix (lsu_checker_stmts ++ lsu_type_suffix) te)
 (node_types_append lsu_checker_stmts lsu_type_suffix (firrtl.LoVerification.LoVerification.node_types lsu_type_prefix te)).
 rewrite (node_types_frame (80123%num) lsu_type_suffix lsu_type_suffix_outside). apply lsu_checker_pass_type.
Qed.

Strategy -100 [nut_initial_known nut_pending].
Lemma lsu_cone_positions_valid : all (fun n => n < size lo_module_0_stmts) lsu_cone_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lsu_cone_member_is_in_module statement :
 List.In statement lsu_cone_stmts -> List.In statement lo_module_0_stmts.
Proof.
 rewrite <- lsu_cone_actual_ast. move=> Member.
 apply List.in_map_iff in Member as [position [Equal Position]]. subst statement.
 apply nth_list_member. exact (input_all_member _ _ lsu_cone_positions_valid position Position).
Qed.
Lemma lsu_cone_member_is_node statement :
 List.In statement lsu_cone_stmts -> exists sink body, statement = @Snode VarOrder.T sink body.
Proof.
 move=> Member. cbn [lsu_cone_stmts] in Member.
 repeat destruct Member as [Equal|Member]; try contradiction;
 subst statement; do 2 eexists; reflexivity.
Qed.
Lemma lsu_cone_member_is_pending sink body :
 List.In (@Snode VarOrder.T sink body) lsu_cone_stmts ->
 List.In (@Snode VarOrder.T sink body) (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. move=> Member. apply snode_is_pending. exact (lsu_cone_member_is_in_module _ Member). Qed.

Lemma lsu_valid_initial_type :
 TE.vtyp (76071%num) (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) = Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma lsu_all_filter {A} (p q : A -> bool) xs :
 all p xs = true -> all p (filter q xs) = true.
Proof.
 induction xs as [|head rest IH]; [reflexivity|].
 move/andP => [Head Rest]. cbn [filter]. case: (q head); [cbn [all]; rewrite Head (IH Rest)|exact (IH Rest)]. reflexivity.
Qed.
Lemma lsu_valid_outside_all_nodes :
 all (type_node_outside (76071%num)) lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lsu_valid_outside_pending_nodes :
 all (type_node_outside (76071%num)) (LoCircuit.LoCircuit.pending lo_module_0_stmts) = true.
Proof. unfold LoCircuit.LoCircuit.pending. apply lsu_all_filter. exact lsu_valid_outside_all_nodes. Qed.
Lemma lsu_type_from_find identifier first second :
 TE.find identifier first = TE.find identifier second -> TE.vtyp identifier first = TE.vtyp identifier second.
Proof. unfold TE.vtyp. move=> Equal. rewrite Equal. reflexivity. Qed.

Local Opaque lo_module_0_stmts.
Lemma lsu_type_complete_positive n te : TE.vtyp (80123%num) (firrtl.LoVerification.LoVerification.complete_types n.+1 lo_module_0_stmts te) = Fuint 1.
Proof. rewrite (complete_types_last_iteration n lo_module_0_stmts te). exact (lsu_type_one_pass (firrtl.LoVerification.LoVerification.complete_types n lo_module_0_stmts te)). Qed.
Definition lsu_canonical_types := firrtl.LoVerification.LoVerification.complete_types (size lo_module_0_stmts) lo_module_0_stmts (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts).
Theorem lsu_canonical_predicate_node_type : TE.vtyp (80123%num) lsu_canonical_types = Fuint 1.
Proof. unfold lsu_canonical_types. destruct (size lo_module_0_stmts) as [|n] eqn:Size.
 - pose proof alu_type_stmts_nonempty as Nonempty. rewrite Size in Nonempty. discriminate Nonempty.
 - apply lsu_type_complete_positive.
Qed.
Theorem lsu_assert88_canonical_predicate_type : firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr lo_assert_88_predicate lsu_canonical_types = Fuint 1.
Proof. exact lsu_canonical_predicate_node_type. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids.
Local Opaque List.In LoFormalNodeEquations.LoFormalNodeEquations.targets_disjoint_known LoFormalNodeEquations.LoFormalNodeEquations.pending_targets.
Local Opaque LoVerification.LoVerification.complete_types LoCircuit.LoCircuit.type_env TE.vtyp LoFirrtl.type_of_fexpr.

Theorem nutcore_evaluation_lsu_value choices phase previous sample resetting states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (N.of_nat 0) [::]
 previous sample resetting = Some states ->
 exists state, LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (80123%num) (LoCircuit.LoCircuit.current_values state) = [::true].
Proof.
 move=> Run.
 have Valid : LoCircuit.LoCircuit.valid_sample lo_module_0_ports sample = true.
 { eapply successful_eval_valid_sample; [exact nutcore_top_lookup|exact Run]. }
 pose proof (@targets_disjoint_valid_sample nut_pending lo_module_0_ports sample
 (NSC.reg_ids lo_module_0_stmts)) as Transport.
 specialize (Transport nutcore_port_identifiers_unique).
 specialize (Transport Valid).
 specialize (Transport nut_pending_targets_disjoint_initial_known).
 rename Transport into Disjoint.
 have [state [Root Snapshot]] := LoFormalSnapshots.LoFormalSnapshots.eval_module_settlement_snapshot choices phase 1
 [::lo_module_0] (N.of_nat 0) [::] previous sample resetting states Run.
 destruct Snapshot as [actual_ports [actual_statements [initial_store [initial_regs
 [final_types [final_known [children [Actual [Initialize Settle]]]]]]]]].
 rewrite nutcore_top_lookup in Actual.
 have ModuleEqual := Some_inj Actual.
 have PortsEqual := f_equal (fun m : LoCircuit.LoCircuit.modul => match m with FInmod _ ps _ | FExmod _ ps _ => ps end) ModuleEqual.
 have StatementsEqual := f_equal (fun m : LoCircuit.LoCircuit.modul => match m with FInmod _ _ ss | FExmod _ _ ss => ss end) ModuleEqual.
 change (lo_module_0_ports = actual_ports) in PortsEqual.
 change (lo_module_0_stmts = actual_statements) in StatementsEqual.
 subst actual_ports actual_statements.
 have TypeFrame : TE.find (76071%num) final_types =
 TE.find (76071%num) (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts).
 { eapply NutProof.X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame; [exact Settle|exact lsu_valid_outside_pending_nodes]. }
 have ValidType : TE.vtyp (76071%num) final_types = Fuint 1.
 { rewrite (lsu_type_from_find _ _ _ TypeFrame). exact lsu_valid_initial_type. }
 have Cone : lsu_cone_equations choices phase [::] final_types (LoCircuit.LoCircuit.current_values state).
 { unfold lsu_cone_equations. apply List.Forall_forall. move=> statement Member.
   have [sink [body Equal]] := lsu_cone_member_is_node statement Member.
   subst statement. change (LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] final_types
    (LoCircuit.LoCircuit.current_values state) sink body).
   eapply LoFormalNodeEquations.LoFormalNodeEquations.successful_settle_node_equations;
    [exact Settle|exact nut_pending_targets_nodup|exact Disjoint|].
   exact (lsu_cone_member_is_pending sink body Member). }
 have [_ Value] := lsu_classification_from_actual_driver_equations choices phase [::]
 final_types (LoCircuit.LoCircuit.current_values state) ValidType Cone.
 change (Some (Store.acc (80123%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]) in Value.
 exists state. split; [exact Root|exact (Some_inj Value)].
Qed.

Theorem nutcore_evaluation_lsu_assertion choices phase previous sample resetting states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (N.of_nat 0) [::]
 previous sample resetting = Some states ->
 lo_assert_backend_exu_lsu_assert_88 choices phase states.
Proof.
 move=> Run. have [state [Root Value]] :=
 nutcore_evaluation_lsu_value choices phase previous sample resetting states Run.
 unfold lo_assert_backend_exu_lsu_assert_88.
 apply (proj2 (instance_free_all_instances_at_root (N.of_nat 0) [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 88 choices phase lo_assert_88_enable
 lo_assert_88_predicate states nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> _. unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact lsu_assert88_canonical_predicate_type.
 - change (Some (Store.acc (80123%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite Value.
Qed.

Theorem lo_assert_backend_exu_lsu_assert_88_valid : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 lo_assert_backend_exu_lsu_assert_88 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _.
 eapply (successful_run_observation choices (N.of_nat 0) [::lo_module_0] inputs result
 (fun phase states => lo_assert_backend_exu_lsu_assert_88 choices phase states)); [|exact (ResetExecution.generated_run_original choices inputs result Run)].
 move=> phase previous sample resetting states Evaluation.
 exact (nutcore_evaluation_lsu_assertion choices phase previous sample resetting states Evaluation).
Qed.

Print Assumptions lo_assert_backend_exu_lsu_assert_88_valid.
