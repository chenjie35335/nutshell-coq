From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoVerification.

(* These facts concern the actual LoCircuit expression evaluator.  They do not
   assume that an arbitrary store is an execution observation. *)
Module C := LoCircuit.LoCircuit.



Definition bit_constant (b : bool) : fexpr VarOrder.T := @Econst VarOrder.T (Fuint 1) [::b].

Lemma bit_constant_type b te :
  firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (bit_constant b) te = Fuint 1.
Proof. reflexivity. Qed.

Lemma bit_constant_value b s te :
  C.value (bit_constant b) s te = [::b].
Proof. reflexivity. Qed.

Lemma true_constant_expr_true ps ss state :
  firrtl.LoVerification.LoVerification.expr_true ps ss (bit_constant true) state.
Proof. split; reflexivity. Qed.

Lemma false_constant_not_expr_true ps ss state :
  ~ firrtl.LoVerification.LoVerification.expr_true ps ss (bit_constant false) state.
Proof. intros [_ H]. discriminate H. Qed.

Lemma expression_without_memory_preserves_register_store
    (e : fexpr VarOrder.T) rs s te :
  exists v, firrtl.Firrtl_with_implicit_widths.LoFirrtl.eval_fexpr e rs s te [::] [::]
    (TE.empty _) (TE.empty _) (TE.empty _) = (rs, v).
Proof.
  induction e as [t bs|op e IH|op e IH|op a IHa b IHb|
    c IHc a IHa b IHb|c IHc a IHa|v]; simpl.
  - eexists; reflexivity.
  - destruct IH as [v Ev]. destruct op; rewrite Ev; eexists; reflexivity.
  - destruct IH as [v Ev]. rewrite Ev. eexists; reflexivity.
  - destruct IHa as [va Ea]. destruct IHb as [vb Eb].
    rewrite Ea Eb. eexists; reflexivity.
  - destruct IHc as [vc Ec]. destruct IHa as [va Ea]. destruct IHb as [vb Eb].
    rewrite Ec Ea Eb. eexists; reflexivity.
  - destruct IHc as [vc Ec]. destruct IHa as [va Ea].
    rewrite Ec Ea. eexists; reflexivity.
  - eexists; reflexivity.
Qed.

Lemma value_binary op a b s te :
  C.value (@Eprim_binop VarOrder.T op a b) s te =
  firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op op (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr a te) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr b te)
    (C.value a s te) (C.value b s te).
Proof.
  unfold C.value. simpl.
  destruct (expression_without_memory_preserves_register_store a Store.empty s te)
    as [va Ea].
  destruct (expression_without_memory_preserves_register_store b Store.empty s te)
    as [vb Eb].
  rewrite Ea Eb. reflexivity.
Qed.

Lemma unsigned_comparison_complement w1 w2 a b :
  firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Bor (Fuint 1) (Fuint 1)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (Fuint w1) (Fuint w2) a b)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Bneq) (Fuint w1) (Fuint w2) a b) = [::true].
Proof.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op firrtl.Firrtl_with_implicit_widths.LoFirrtl.binop_bcmp].
  destruct (zext (maxn (size a) (size b) - size a) a ==
    zext (maxn (size a) (size b) - size b) b); reflexivity.
Qed.

Lemma unsigned_equality_reflexive w1 w2 a :
  firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (Fuint w1) (Fuint w2) a a = [::true].
Proof.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op firrtl.Firrtl_with_implicit_widths.LoFirrtl.binop_bcmp]. rewrite eqxx. reflexivity.
Qed.

Lemma value_equality_of_equal_values a b s te w1 w2 :
  firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr a te = Fuint w1 ->
  firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr b te = Fuint w2 ->
  C.value a s te = C.value b s te ->
  C.value (@Eprim_binop VarOrder.T (Bcomp Beq) a b) s te = [::true].
Proof.
  intros Ta Tb Values. rewrite value_binary Ta Tb Values.
  exact (unsigned_equality_reflexive w1 w2 (C.value b s te)).
Qed.

Definition eq_neq_disjunction (a b : fexpr VarOrder.T) : fexpr VarOrder.T :=
  @Eprim_binop VarOrder.T Bor
    (@Eprim_binop VarOrder.T (Bcomp Beq) a b)
    (@Eprim_binop VarOrder.T (Bcomp Bneq) a b).

Lemma eq_neq_disjunction_value a b s te w1 w2 :
  firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr a te = Fuint w1 ->
  firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr b te = Fuint w2 ->
  C.value (eq_neq_disjunction a b) s te = [::true].
Proof.
  intros Ta Tb. unfold eq_neq_disjunction.
  rewrite !value_binary. simpl. rewrite Ta Tb.
  exact (unsigned_comparison_complement w1 w2 (C.value a s te) (C.value b s te)).
Qed.

Lemma eq_neq_disjunction_type a b te w1 w2 :
  firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr a te = Fuint w1 ->
  firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr b te = Fuint w2 ->
  firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (eq_neq_disjunction a b) te = Fuint 1.
Proof.
  intros Ta Tb. reflexivity.
Qed.

Lemma eq_neq_disjunction_expr_true ps ss a b state w1 w2 :
  let te := firrtl.LoVerification.LoVerification.complete_types (size ss) ss (C.type_env ps ss) in
  firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr a te = Fuint w1 ->
  firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr b te = Fuint w2 ->
  firrtl.LoVerification.LoVerification.expr_true ps ss (eq_neq_disjunction a b) state.
Proof.
  intros te Ta Tb. split.
  - exact (eq_neq_disjunction_type a b te w1 w2 Ta Tb).
  - exact (eq_neq_disjunction_value a b (C.current_values state) te w1 w2 Ta Tb).
Qed.

Lemma true_constant_local_property ps ss en state :
  firrtl.LoVerification.LoVerification.local_property ps ss en (bit_constant true) state.
Proof. intros _. apply true_constant_expr_true. Qed.

Lemma false_enable_local_property ps ss predicate state :
  firrtl.LoVerification.LoVerification.local_property ps ss (bit_constant false) predicate state.
Proof. intros H. exfalso. exact (false_constant_not_expr_true ps ss state H). Qed.

Lemma local_property_of_observed_values ps ss en predicate state :
  let te := firrtl.LoVerification.LoVerification.complete_types (size ss) ss (C.type_env ps ss) in
  firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr predicate te = Fuint 1 ->
  C.value predicate (C.current_values state) te = [::true] ->
  firrtl.LoVerification.LoVerification.local_property ps ss en predicate state.
Proof. intros te Typ Value _. exact (conj Typ Value). Qed.

Lemma all_instances_from_local c mi en predicate states :
  (forall top ms path, c = @Fcircuit VarOrder.T top ms ->
    firrtl.LoVerification.LoVerification.module_at ms top path = Some mi ->
    exists ps ss state,
      C.find_module mi ms = Some (@FInmod VarOrder.T mi ps ss) /\
      C.state_at path states = Some state /\
      firrtl.LoVerification.LoVerification.local_property ps ss en predicate state) ->
  firrtl.LoVerification.LoVerification.all_instances c mi en predicate states.
Proof.
  destruct c as [top ms]. intros H path Path.
  destruct (H top ms path Logic.eq_refl Path) as [ps [ss [state [Mod [State Property]]]]].
  rewrite Mod State. exact Property.
Qed.

Lemma all_instances_at_root top ms en predicate states ps ss state :
  firrtl.LoVerification.LoVerification.all_instances (@Fcircuit VarOrder.T top ms) top en predicate states ->
  C.find_module top ms = Some (@FInmod VarOrder.T top ps ss) ->
  C.state_at [::] states = Some state ->
  firrtl.LoVerification.LoVerification.local_property ps ss en predicate state.
Proof.
  intros All Mod State. specialize (All [::] Logic.eq_refl).
  rewrite Mod State in All. exact All.
Qed.

(* The Boolean identities used by the source ALU and LSU self-checks.  Connecting
   the corresponding generated nodes to these Booleans remains a separate duty. *)
Lemma alu_complementary_encoding_check (is_standard valid : bool) :
  is_standard || ~~ is_standard || ~~ valid = true.
Proof. destruct is_standard, valid; reflexivity. Qed.

Lemma lsu_atomic_classification_exclusive (atomic lr sc : bool) :
  ~~ atomic || ~~ (atomic && ~~ lr && ~~ sc) || ~~ lr || ~~ sc = true.
Proof. destruct atomic, lr, sc; reflexivity. Qed.

Print Assumptions all_instances_from_local.
Print Assumptions expression_without_memory_preserves_register_store.
Print Assumptions eq_neq_disjunction_expr_true.
Print Assumptions value_equality_of_equal_values.
Print Assumptions alu_complementary_encoding_check.
