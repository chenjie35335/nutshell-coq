From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoVerification LoFormalExpr LoFormalVerification LoFormalCircuit
  LoFormalNodeEquations LoFormalSnapshots.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoRunObservation LoRootInstances LoExpressionFacts.
From NutFixed Require Import UpdatedStatic ResetExecution.

(* ALU.scala:122 checks the disjunction of low bits equal to 11,
   their complement isRVC, and !valid. This proof uses the generated
   expression and the observation type computed by the checker. *)

(* These are the actual generated Snode declarations, in source dependency
   order. The two frontier wires are the instruction and valid inputs; their
   values are deliberately arbitrary. No ISA/retirement correctness is assumed. *)
Definition alu_cone_stmts : seq C.stmt :=
  [:: lo_module_0_stmt_17544; lo_module_0_stmt_17545;
      lo_module_0_stmt_17546; lo_module_0_stmt_17547;
      lo_module_0_stmt_17548; lo_module_0_stmt_17549;
      lo_module_0_stmt_17550].
Definition alu_cone_positions : seq nat :=
  [::17544;17545;17546;17547;17548;17549;17550].

Example alu_original_predicate_is_generated_node :
  lo_assert_89_predicate = @Eref VarOrder.T (80735%num).
Proof. reflexivity. Qed.

Example alu_frontier_declarations :
  lo_module_0_stmt_17385 = @Swire VarOrder.T (76113%num) (Fuint 64) /\
  lo_module_0_stmt_17378 = @Swire VarOrder.T (76119%num) (Fuint 1).
Proof. split; reflexivity. Qed.

Example alu_cone_is_actual_ast_slice :
  map (fun n => nth (@Sskip VarOrder.T) lo_module_0_stmts n)
      alu_cone_positions = alu_cone_stmts.
Proof. vm_compute. reflexivity. Qed.

(* A typed observation equation is the exact Snode driver equation, including
   its declared/inferred output type and the evaluator's fit. It is not an
   assertion premise, equality between checker inputs, or reachability axiom.
   The evaluation lemma below obtains them from the completed settlement. *)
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
  firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr lo_assert_89_predicate te = Fuint 1 /\
  firrtl.LoFormalExpr.LoFormalExpr.formal_value choices phase path (firrtl.LoFormalExpr.LoFormalExpr.PropertyPredicate 89)
    lo_assert_89_predicate s te = Some [::true].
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
  cbn [lo_module_0_stmt_17544 lo_module_0_stmt_17545 lo_module_0_stmt_17546
    lo_module_0_stmt_17547 lo_module_0_stmt_17548 lo_module_0_stmt_17549
    lo_module_0_stmt_17550 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T0,T1,T2,T3,T4,T5,T6.
  rewrite T3 T1 in T4. rewrite T4 T5 in T6.
  split.
  - exact T6.
  - change (Some (Store.acc (80735%num) s) = Some [::true]).
    f_equal.
    cbn [lo_module_0_stmt_17544 lo_module_0_stmt_17545 lo_module_0_stmt_17546
      lo_module_0_stmt_17547 lo_module_0_stmt_17548 lo_module_0_stmt_17549
      lo_module_0_stmt_17550] in V0,V1,V2,V3,V4,V5,V6.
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
(* Canonical checker typing, independent of runtime store/evaluator facts.
   No typing premise about the initial environment is assumed. *)
Definition type_node_outside (identifier : VarOrder.T) (st : firrtl.LoCircuit.LoCircuit.stmt) : bool :=
  match st with Snode sink _ => identifier != sink | _ => true end.

Lemma node_types_append prefix suffix te :
  firrtl.LoVerification.LoVerification.node_types (prefix ++ suffix) te = firrtl.LoVerification.LoVerification.node_types suffix (firrtl.LoVerification.LoVerification.node_types prefix te).
Proof. unfold firrtl.LoVerification.LoVerification.node_types. rewrite List.fold_left_app. reflexivity. Qed.

Lemma node_types_frame identifier ss :
  all (type_node_outside identifier) ss ->
  forall te, TE.vtyp identifier (firrtl.LoVerification.LoVerification.node_types ss te) = TE.vtyp identifier te.
Proof.
  elim: ss => [|st rest IH] /=.
  - intros _ te. reflexivity.
  - move/andP => [Head Tail]. intros te.
    change (TE.vtyp identifier (firrtl.LoVerification.LoVerification.node_types rest
      (match st with Snode sink body => TE.add sink (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr body te) te
       | _ => te end)) = TE.vtyp identifier te).
    rewrite (IH Tail). destruct st; try reflexivity.
    exact (TE.vtyp_add_neq Head).
Qed.

Lemma type_lookup_add identifier sink typ te :
  TE.vtyp identifier (TE.add sink typ te) =
    if identifier == sink then typ else TE.vtyp identifier te.
Proof.
  case Same: (identifier == sink).
  - exact (TE.vtyp_add_eq Same).
  - apply TE.vtyp_add_neq. by rewrite Same.
Qed.

Definition alu_type_cone : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_17544;lo_module_0_stmt_17545;lo_module_0_stmt_17546;lo_module_0_stmt_17547;lo_module_0_stmt_17548;lo_module_0_stmt_17549;lo_module_0_stmt_17550].

(* Split at the seven consecutive nodes once. Computing just the short
   middle list avoids expanding every chunk of the generated module. *)
Definition alu_type_prefix := take 17544 lo_module_0_stmts.
Definition alu_type_suffix := drop 7 (drop 17544 lo_module_0_stmts).
Lemma alu_slice : take 7 (drop 17544 lo_module_0_stmts) = alu_type_cone.
Proof. vm_compute. reflexivity. Qed.
Lemma alu_type_actual_list_split :
  lo_module_0_stmts = alu_type_prefix ++ alu_type_cone ++ alu_type_suffix.
Proof.
  unfold alu_type_prefix, alu_type_suffix.
  by rewrite -alu_slice !cat_take_drop.
Qed.
Lemma alu_type_suffix_outside :
  all (type_node_outside (80735%num)) alu_type_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma alu_type_cone_predicate_type te : TE.vtyp (80735%num) (firrtl.LoVerification.LoVerification.node_types alu_type_cone te) = Fuint 1.
Proof. unfold firrtl.LoVerification.LoVerification.node_types,alu_type_cone.
 cbn [List.fold_left lo_module_0_stmt_17544 lo_module_0_stmt_17545 lo_module_0_stmt_17546 lo_module_0_stmt_17547 lo_module_0_stmt_17548 lo_module_0_stmt_17549 lo_module_0_stmt_17550 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr].
 rewrite !type_lookup_add. vm_compute. reflexivity. Qed.
Lemma alu_type_one_pass te : TE.vtyp (80735%num) (firrtl.LoVerification.LoVerification.node_types lo_module_0_stmts te) = Fuint 1.
Proof.
 rewrite alu_type_actual_list_split (node_types_append alu_type_prefix (alu_type_cone ++ alu_type_suffix) te)
 (node_types_append alu_type_cone alu_type_suffix (firrtl.LoVerification.LoVerification.node_types alu_type_prefix te)).
 rewrite (node_types_frame (80735%num) alu_type_suffix alu_type_suffix_outside). apply alu_type_cone_predicate_type.
Qed.
Lemma alu_type_stmts_nonempty : 0 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts.
Lemma complete_types_last_iteration n ss : forall te,
  firrtl.LoVerification.LoVerification.complete_types n.+1 ss te = firrtl.LoVerification.LoVerification.node_types ss (firrtl.LoVerification.LoVerification.complete_types n ss te).
Proof.
  elim: n => [|n IH] te.
  - reflexivity.
  - simpl. exact (IH (firrtl.LoVerification.LoVerification.node_types ss te)).
Qed.

Lemma alu_type_complete_positive n te : TE.vtyp (80735%num) (firrtl.LoVerification.LoVerification.complete_types n.+1 lo_module_0_stmts te) = Fuint 1.
Proof. rewrite (complete_types_last_iteration n lo_module_0_stmts te). exact (alu_type_one_pass (firrtl.LoVerification.LoVerification.complete_types n lo_module_0_stmts te)). Qed.
Definition alu_canonical_types := firrtl.LoVerification.LoVerification.complete_types (size lo_module_0_stmts) lo_module_0_stmts (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts).
Theorem alu_canonical_predicate_node_type : TE.vtyp (80735%num) alu_canonical_types = Fuint 1.
Proof. unfold alu_canonical_types. destruct (size lo_module_0_stmts) as [|n] eqn:Size.
 - pose proof alu_type_stmts_nonempty as Nonempty. rewrite Size in Nonempty. discriminate Nonempty.
 - apply alu_type_complete_positive.
Qed.
Theorem alu_assert89_canonical_predicate_type : firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr lo_assert_89_predicate alu_canonical_types = Fuint 1.
Proof. exact alu_canonical_predicate_node_type. Qed.

Strategy -100 [nut_initial_known nut_pending].
Lemma alu_cone_member_is_in_module statement :
 List.In statement alu_cone_stmts -> List.In statement lo_module_0_stmts.
Proof.
 move=> Member. rewrite alu_type_actual_list_split.
 apply List.in_or_app. right. apply List.in_or_app. left. exact Member.
Qed.

Lemma alu_cone_member_is_node statement :
 List.In statement alu_cone_stmts ->
 exists sink body, statement = @Snode VarOrder.T sink body.
Proof.
 move=> Member. cbn [alu_cone_stmts] in Member.
 destruct Member as [Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|Empty]]]]]]];
 try contradiction; subst statement; do 2 eexists; reflexivity.
Qed.

Lemma alu_cone_member_is_pending sink body :
 List.In (@Snode VarOrder.T sink body) alu_cone_stmts ->
 List.In (@Snode VarOrder.T sink body) (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. apply snode_is_pending.
 exact (alu_cone_member_is_in_module _ Member).
Qed.

Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids.
Local Opaque List.In LoFormalNodeEquations.LoFormalNodeEquations.targets_disjoint_known LoFormalNodeEquations.LoFormalNodeEquations.pending_targets.
Local Opaque LoVerification.LoVerification.complete_types LoCircuit.LoCircuit.type_env TE.vtyp LoFirrtl.type_of_fexpr.

Theorem nutcore_evaluation_alu_value choices phase previous sample resetting states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (N.of_nat 0) [::]
   previous sample resetting = Some states ->
 exists state, LoCircuit.LoCircuit.state_at [::] states = Some state /\
   Store.acc (N.of_nat 80735) (LoCircuit.LoCircuit.current_values state) = [::true].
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
 have [state [types [Root Equations]]] :=
   LoFormalSnapshots.LoFormalSnapshots.eval_module_node_equations choices phase 1 [::lo_module_0] (N.of_nat 0)
     [::] previous sample resetting states lo_module_0_ports lo_module_0_stmts
     nutcore_top_lookup Run nut_pending_targets_nodup Disjoint.
 have Cone : alu_cone_equations choices phase [::] types (LoCircuit.LoCircuit.current_values state).
 { unfold alu_cone_equations. apply List.Forall_forall. move=> statement Member.
   have [sink [body Equal]] := alu_cone_member_is_node statement Member.
   subst statement. change (LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] types
     (LoCircuit.LoCircuit.current_values state) sink body).
   apply Equations. exact (alu_cone_member_is_pending sink body Member). }
 have [_ Value] := alu_encoding_value_from_actual_driver_equations choices phase [::]
   types (LoCircuit.LoCircuit.current_values state) Cone.
 change (Some (Store.acc (N.of_nat 80735) (LoCircuit.LoCircuit.current_values state)) = Some [::true]) in Value.
 exists state. split; [exact Root|]. exact (Some_inj Value).
Qed.

Theorem nutcore_evaluation_alu_assertion choices phase previous sample resetting states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (N.of_nat 0) [::]
   previous sample resetting = Some states ->
 lo_assert_backend_exu_alu_assert_89 choices phase states.
Proof.
 move=> Run. have [state [Root Value]] :=
   nutcore_evaluation_alu_value choices phase previous sample resetting states Run.
 unfold lo_assert_backend_exu_alu_assert_89.
 apply (proj2 (instance_free_all_instances_at_root (N.of_nat 0) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 89 choices phase lo_assert_89_enable
   lo_assert_89_predicate states nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> _. unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact alu_assert89_canonical_predicate_type.
 - change (Some (Store.acc (N.of_nat 80735) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite Value.
Qed.

Theorem lo_assert_backend_exu_alu_assert_89_valid : forall choices inputs result,
 generated_lo_run choices inputs = Some result ->
 lo_assumptions_along choices inputs ->
 lo_assert_backend_exu_alu_assert_89 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _.
 eapply (successful_run_observation choices (N.of_nat 0) [::lo_module_0] inputs result
   (fun phase states => lo_assert_backend_exu_alu_assert_89 choices phase states)); [|exact (ResetExecution.generated_run_original choices inputs result Run)].
 move=> phase previous sample resetting states Evaluation.
 exact (nutcore_evaluation_alu_assertion choices phase previous sample resetting states Evaluation).
Qed.

Print Assumptions lo_assert_backend_exu_alu_assert_89_valid.
