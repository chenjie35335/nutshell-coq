From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoVerification LoFormalExpr LoFormalVerification.
From NutProof Require Import NutCoreModel LoExpressionFacts.







(* These are the actual generated Snode declarations, in source dependency
   order. The two frontier wires are the instruction and valid inputs; their
   values are deliberately arbitrary. No ISA/retirement correctness is assumed. *)
Definition alu_cone_stmts : seq C.stmt :=
  [:: lo_module_0_stmt_17091; lo_module_0_stmt_17092;
      lo_module_0_stmt_17093; lo_module_0_stmt_17094;
      lo_module_0_stmt_17095; lo_module_0_stmt_17096;
      lo_module_0_stmt_17097].
Definition alu_cone_positions : seq nat :=
  [::17091;17092;17093;17094;17095;17096;17097].

Example alu_original_predicate_is_generated_node :
  lo_assert_99_predicate = @Eref VarOrder.T (45520%num).
Proof. reflexivity. Qed.

Example alu_frontier_declarations :
  lo_module_0_stmt_16932 = @Swire VarOrder.T (41615%num) (Fuint 64) /\
  lo_module_0_stmt_16925 = @Swire VarOrder.T (41621%num) (Fuint 1).
Proof. split; reflexivity. Qed.

Example alu_cone_is_actual_ast_slice :
  map (fun n => nth (@Sskip VarOrder.T) lo_module_0_stmts n)
      alu_cone_positions = alu_cone_stmts.
Proof. vm_compute. reflexivity. Qed.

(* A typed observation equation is the exact Snode driver equation, including
   its declared/inferred output type and the evaluator's fit. It is not an
   assertion premise, equality between checker inputs, or reachability axiom.
   Deriving these equations from an actual settled execution is still pending. *)
Definition alu_typed_node_equation choices phase path te s (st : firrtl.LoCircuit.LoCircuit.stmt) : Prop :=
  match st with
  | Snode sink body =>
      TE.vtyp sink te = firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr body te /\
      exists word,
        firrtl.LoFormalExpr.LoFormalExpr.formal_value choices phase path (firrtl.LoFormalExpr.LoFormalExpr.NodeBody sink) body s te = Some word /\
        Store.acc sink s = firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr body te) word
  | _ => False
  end.
Definition alu_cone_equations choices phase path te s : Prop :=
  List.Forall (alu_typed_node_equation choices phase path te s) alu_cone_stmts.

Lemma alu_node_equation_legacy choices phase path te s sink body :
  alu_typed_node_equation choices phase path te s (@Snode VarOrder.T sink body) ->
  firrtl.LoFormalExpr.LoFormalExpr.invalid_free body = true ->
  TE.vtyp sink te = firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr body te /\
  Store.acc sink s = firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr body te) (firrtl.LoCircuit.LoCircuit.value body s te).
Proof.
  intros [NodeType [word [Value Sink]]] Free. split; [exact NodeType|].
  rewrite (firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value body choices phase path (firrtl.LoFormalExpr.LoFormalExpr.NodeBody sink) s te Free) in Value.
  inversion Value; subst word. exact Sink.
Qed.

Lemma alu_value_ref v s te :
  C.value (@Eref VarOrder.T v) s te = Store.acc v s.
Proof. reflexivity. Qed.

Lemma alu_value_literal t word s te :
  C.value (@Econst VarOrder.T t word) s te =
    match t with Fuint width => zext (width - size word) word
    | Fsint width => sext (width - size word) word | _ => word end.
Proof. reflexivity. Qed.

Lemma alu_fitted_comparison_complement a b :
  firrtl.LoCircuit.LoCircuit.fit (Fuint 1)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Bor (Fuint 1) (Fuint 1)
      (firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 2) (Fuint 2) a b))
      (firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Bneq) (Fuint 2) (Fuint 2) a b))) = [::true].
Proof.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op firrtl.Firrtl_with_implicit_widths.LoFirrtl.binop_bcmp].
  destruct (zext (maxn (size a) (size b) - size a) a ==
    zext (maxn (size a) (size b) - size b) b); reflexivity.
Qed.

Lemma alu_or_true_fitted word :
  firrtl.LoCircuit.LoCircuit.fit (Fuint 1)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Bor (Fuint 1) (Fuint 1) [::true]
      (firrtl.LoCircuit.LoCircuit.fit (Fuint 1) word)) = [::true].
Proof.
  destruct word as [|bit tail]; [reflexivity|].
  cbn [firrtl.LoCircuit.LoCircuit.fit sizeof_fgtyp].
  have Width : (1 - size (bit :: tail) = 0)%nat.
  { change (1 - (size tail).+1 = 0)%nat. rewrite subSS sub0n. reflexivity. }
  have One : take 1 (bit :: tail) = [::bit].
  { by rewrite take_cons take0. }
  rewrite Width zext0 One. destruct bit; reflexivity.
Qed.

(* Abstract only the store and type environment, never the actual expressions. *)
Lemma alu_encoding_value_from_actual_driver_equations choices phase path te s :
  alu_cone_equations choices phase path te s ->
  firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr lo_assert_99_predicate te = Fuint 1 /\
  firrtl.LoFormalExpr.LoFormalExpr.formal_value choices phase path (firrtl.LoFormalExpr.LoFormalExpr.PropertyPredicate 99)
    lo_assert_99_predicate s te = Some [::true].
Proof.
  intros Equations.
  inversion Equations as [|a0 l0 E0 Tail0]; subst.
  inversion Tail0 as [|a1 l1 E1 Tail1]; subst.
  inversion Tail1 as [|a2 l2 E2 Tail2]; subst.
  inversion Tail2 as [|a3 l3 E3 Tail3]; subst.
  inversion Tail3 as [|a4 l4 E4 Tail4]; subst.
  inversion Tail4 as [|a5 l5 E5 Tail5]; subst.
  inversion Tail5 as [|a6 l6 E6 Tail6]; subst.
  pose proof (alu_node_equation_legacy choices phase path te s _ _ E0 Logic.eq_refl) as [T0 V0].
  pose proof (alu_node_equation_legacy choices phase path te s _ _ E1 Logic.eq_refl) as [T1 V1].
  pose proof (alu_node_equation_legacy choices phase path te s _ _ E2 Logic.eq_refl) as [T2 V2].
  pose proof (alu_node_equation_legacy choices phase path te s _ _ E3 Logic.eq_refl) as [T3 V3].
  pose proof (alu_node_equation_legacy choices phase path te s _ _ E4 Logic.eq_refl) as [T4 V4].
  pose proof (alu_node_equation_legacy choices phase path te s _ _ E5 Logic.eq_refl) as [T5 V5].
  pose proof (alu_node_equation_legacy choices phase path te s _ _ E6 Logic.eq_refl) as [T6 V6].
  cbn [lo_module_0_stmt_17091 lo_module_0_stmt_17092 lo_module_0_stmt_17093
    lo_module_0_stmt_17094 lo_module_0_stmt_17095 lo_module_0_stmt_17096
    lo_module_0_stmt_17097 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T0,T1,T2,T3,T4,T5,T6.
  rewrite T3 T1 in T4. rewrite T4 T5 in T6.
  split.
  - exact T6.
  - change (Some (Store.acc (45520%num) s) = Some [::true]).
    f_equal.
    cbn [lo_module_0_stmt_17091 lo_module_0_stmt_17092 lo_module_0_stmt_17093
      lo_module_0_stmt_17094 lo_module_0_stmt_17095 lo_module_0_stmt_17096
      lo_module_0_stmt_17097] in V0,V1,V2,V3,V4,V5,V6.
    rewrite !value_binary in V1,V3,V4,V5,V6.
    cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V1,V3,V4,V5,V6.
    rewrite T0 in V1. rewrite T2 in V3. rewrite T3 T1 in V4.
    rewrite T4 T5 in V6.
    rewrite !alu_value_ref !alu_value_literal in V1,V3,V4,V5,V6.
    rewrite V6 V4 V3 V1 V2.
    rewrite <- V0.
    rewrite alu_fitted_comparison_complement V5.
    apply alu_or_true_fitted.
Qed.

(* These seven equations must still be derived from the selected formal
   runner, including its successful settling and final type reconstruction.
   This condition is explicit and is NOT an original-assertion completion. *)
Definition alu_observation_equations choices phase path (state : firrtl.LoCircuit.LoCircuit.module_state) : Prop :=
  let te := firrtl.LoVerification.LoVerification.complete_types (size lo_module_0_stmts) lo_module_0_stmts
    (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) in
  alu_cone_equations choices phase path te (firrtl.LoCircuit.LoCircuit.current_values state).

Theorem alu_original_local_property_from_driver_equations choices phase path state :
  alu_observation_equations choices phase path state ->
  firrtl.LoFormalVerification.LoFormalVerification.local_property 99 choices phase path lo_module_0_ports lo_module_0_stmts
    lo_assert_99_enable lo_assert_99_predicate state.
Proof.
  intros Equations _. unfold firrtl.LoFormalVerification.LoFormalVerification.expr_true.
  exact (alu_encoding_value_from_actual_driver_equations choices phase path
    (firrtl.LoVerification.LoVerification.complete_types (size lo_module_0_stmts) lo_module_0_stmts
      (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts))
    (firrtl.LoCircuit.LoCircuit.current_values state) Equations).
Qed.

Print Assumptions alu_cone_is_actual_ast_slice.
Print Assumptions alu_encoding_value_from_actual_driver_equations.
Print Assumptions alu_original_local_property_from_driver_equations.

