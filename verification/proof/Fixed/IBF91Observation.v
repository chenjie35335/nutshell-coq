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

From NutProof Require Import TypeFlowCertificates TypeFlowCheckedFieldsSound.
From NutProof Require X0ConnectionEquations DecoderMaskProjection UIntComparisonZero.
From NutFixed Require Import ALU89Proof DUTAdd64Cone.

From NutFixed Require Import IBF91Cone.

(* Both roots are comparison nodes. The checker uses a separate canonical
   type table, so establish their widths independently of the runtime store. *)
Definition checker_nodes := [:: lo_module_0_stmt_9801; lo_module_0_stmt_9802; lo_module_0_stmt_9803].
Definition before_checker := take 9801 lo_module_0_stmts.
Definition after_checker := drop 3 (drop 9801 lo_module_0_stmts).
Lemma checker_slice : take 3 (drop 9801 lo_module_0_stmts) = checker_nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma checker_split :
  lo_module_0_stmts = before_checker ++ checker_nodes ++ after_checker.
Proof.
  unfold before_checker, after_checker.
  by rewrite -checker_slice !cat_take_drop.
Qed.
Lemma checker_frame :
  all (type_node_outside 86747%num) after_checker = true /\
  all (type_node_outside 86748%num) after_checker = true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma checker_types te :
  let final := LoVerification.node_types checker_nodes te in
  TE.vtyp 86747%num final = Fuint 1 /\ TE.vtyp 86748%num final = Fuint 1.
Proof.
  unfold LoVerification.node_types, checker_nodes.
  cbn [List.fold_left lo_module_0_stmt_9801 lo_module_0_stmt_9802 lo_module_0_stmt_9803 LoFirrtl.type_of_fexpr].
  split; rewrite !type_lookup_add; vm_compute; reflexivity.
Qed.
Local Opaque lo_module_0_stmts.
Lemma full_pass_types te :
  let final := LoVerification.node_types lo_module_0_stmts te in
  TE.vtyp 86747%num final = Fuint 1 /\ TE.vtyp 86748%num final = Fuint 1.
Proof.
  rewrite checker_split (node_types_append before_checker (checker_nodes ++ after_checker) te)
    (node_types_append checker_nodes after_checker (LoVerification.node_types before_checker te)).
  cbv zeta.
  rewrite (node_types_frame _ _ (proj1 checker_frame))
    (node_types_frame _ _ (proj2 checker_frame)).
  apply checker_types.
Qed.
Lemma both_canonical_bits :
  TE.vtyp 86747%num alu_canonical_types = Fuint 1 /\
  TE.vtyp 86748%num alu_canonical_types = Fuint 1.
Proof.
  unfold alu_canonical_types. destruct (size lo_module_0_stmts) as [|n] eqn:Count.
  - have Positive := alu_type_stmts_nonempty. by rewrite Count in Positive.
  - rewrite (complete_types_last_iteration n lo_module_0_stmts).
    exact (full_pass_types _).
Qed.
Local Opaque TE.vtyp LoVerification.complete_types NSC.type_env.
Lemma enable_iff choices phase state bit :
  Store.acc 86748%num (NSC.current_values state) = [::bit] ->
  (LoFormalVerification.expr_true choices phase [::] (LoFormalExpr.PropertyEnable 91)
    lo_module_0_ports lo_module_0_stmts lo_assert_91_enable state <-> bit = true).
Proof.
  move=> Enable. unfold LoFormalVerification.expr_true. fold alu_canonical_types.
  rewrite (LoFormalExpr.invalid_free_value lo_assert_91_enable choices phase [::]
    (LoFormalExpr.PropertyEnable 91) (NSC.current_values state) alu_canonical_types (erefl true)).
  unfold lo_assert_91_enable. rewrite !value_binary.
  cbn [LoFirrtl.type_of_fexpr].
  rewrite (proj2 both_canonical_bits) !alu_value_literal !alu_value_ref Enable.
  destruct bit.
  - split; [intros; reflexivity | intros; split; reflexivity].
  - split; [move=> [_ H]; discriminate H | discriminate].
Qed.
Lemma predicate_iff choices phase state bit :
  Store.acc 86747%num (NSC.current_values state) = [::bit] ->
  (LoFormalVerification.expr_true choices phase [::] (LoFormalExpr.PropertyPredicate 91)
    lo_module_0_ports lo_module_0_stmts lo_assert_91_predicate state <-> bit = true).
Proof.
  move=> Predicate.
  change (TE.vtyp 86747%num alu_canonical_types = Fuint 1 /\
    Some (Store.acc 86747%num (NSC.current_values state)) = Some [::true] <-> bit = true).
  rewrite Predicate (proj1 both_canonical_bits).
  split; [by move=> [_ [->]]|by move=> ->].
Qed.
Definition observation_protocol (states : NSC.circuit_state) : Prop :=
  forall state, NSC.state_at [::] states = Some state ->
    protocol (NSC.current_values state) = true.

Lemma rooted_iff choices phase states state predicate enable :
  NSC.state_at [::] states = Some state ->
  Store.acc 86747%num (NSC.current_values state) = [::predicate] ->
  Store.acc 86748%num (NSC.current_values state) = [::enable] ->
  (lo_assert_frontend_ibf_assert_91 choices phase states <-> (enable = true -> predicate = true)).
Proof.
  move=> Root Pred En. unfold lo_assert_frontend_ibf_assert_91.
  eapply iff_trans. exact (instance_free_all_instances_at_root 0%num [::lo_module_0]
    lo_module_0_ports lo_module_0_stmts 91 choices phase lo_assert_91_enable
    lo_assert_91_predicate states nutcore_top_lookup nutcore_instance_free).
  rewrite Root.
  unfold LoFormalVerification.local_property.
  have E := enable_iff choices phase state enable En.
  have P := predicate_iff choices phase state predicate Pred.
  split.
  - move=> H A. exact (proj1 P (H (proj2 E A))).
  - move=> H A. exact (proj2 P (H (proj1 E A))).
Qed.
