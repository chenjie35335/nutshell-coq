From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalSnapshots
  LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ALUEncodingCone ALUTypeEnvironment
  NutCoreStatic LoInputKeys LoRunObservation LoRootInstances LoEvalInputs.

Module OA_C := LoCircuit.LoCircuit.
Module OA_R := LoFormalCircuit.LoFormalCircuit.
Module OA_F := LoFormalExpr.LoFormalExpr.
Module OA_P := LoFormalVerification.LoFormalVerification.
Module OA_S := LoFormalSnapshots.LoFormalSnapshots.
Module OA_N := LoFormalNodeEquations.LoFormalNodeEquations.

(* Expand these small aliases before conversion considers reducing the concrete
   64k-statement pending/register lists. This changes only conversion strategy,
   not the statements or the evaluator. *)
Strategy -100 [nut_initial_known nut_pending].

Lemma nutcore_top_lookup :
 OA_C.find_module (N.of_nat 0) [::lo_module_0] =
 Some (@FInmod VarOrder.T (N.of_nat 0) lo_module_0_ports lo_module_0_stmts).
Proof. reflexivity. Qed.

Lemma nutcore_port_identifiers_unique : uniq (map OA_C.port_id lo_module_0_ports) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma nutcore_instance_free : instance_free lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.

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

(* Keep the filter conversion abstract: applying List.filter_In directly to
   the 64k-statement concrete model forces a needless full-list conversion. *)
Lemma snode_is_pending statements sink body :
 List.In (@Snode VarOrder.T sink body) statements ->
 List.In (@Snode VarOrder.T sink body) (OA_C.pending statements).
Proof.
 move=> Member. unfold OA_C.pending. apply List.filter_In. split;
 [exact Member|reflexivity].
Qed.

Lemma alu_cone_member_is_pending sink body :
 List.In (@Snode VarOrder.T sink body) alu_cone_stmts ->
 List.In (@Snode VarOrder.T sink body) (OA_C.pending lo_module_0_stmts).
Proof.
 move=> Member. apply snode_is_pending.
 exact (alu_cone_member_is_in_module _ Member).
Qed.

Local Opaque lo_module_0_stmts OA_C.pending OA_C.reg_ids.
Local Opaque List.In OA_N.targets_disjoint_known OA_N.pending_targets.
Local Opaque LoVerification.LoVerification.complete_types OA_C.type_env TE.vtyp LoFirrtl.type_of_fexpr.

Theorem nutcore_evaluation_alu_value choices phase previous sample resetting states :
 OA_R.eval_module choices phase 1 [::lo_module_0] (N.of_nat 0) [::]
   previous sample resetting = Some states ->
 exists state, OA_C.state_at [::] states = Some state /\
   Store.acc (N.of_nat 45520) (OA_C.current_values state) = [::true].
Proof.
 move=> Run.
 have Valid : OA_C.valid_sample lo_module_0_ports sample = true.
 { eapply successful_eval_valid_sample; [exact nutcore_top_lookup|exact Run]. }
 pose proof (@targets_disjoint_valid_sample nut_pending lo_module_0_ports sample
   (NSC.reg_ids lo_module_0_stmts)) as Transport.
 specialize (Transport nutcore_port_identifiers_unique).
 specialize (Transport Valid).
 specialize (Transport nut_pending_targets_disjoint_initial_known).
 rename Transport into Disjoint.
 have [state [types [Root Equations]]] :=
   OA_S.eval_module_node_equations choices phase 1 [::lo_module_0] (N.of_nat 0)
     [::] previous sample resetting states lo_module_0_ports lo_module_0_stmts
     nutcore_top_lookup Run nut_pending_targets_nodup Disjoint.
 have Cone : alu_cone_equations choices phase [::] types (OA_C.current_values state).
 { unfold alu_cone_equations. apply List.Forall_forall. move=> statement Member.
   have [sink [body Equal]] := alu_cone_member_is_node statement Member.
   subst statement. change (OA_N.final_node_equation choices phase [::] types
     (OA_C.current_values state) sink body).
   apply Equations. exact (alu_cone_member_is_pending sink body Member). }
 have [_ Value] := alu_encoding_value_from_actual_driver_equations choices phase [::]
   types (OA_C.current_values state) Cone.
 change (Some (Store.acc (N.of_nat 45520) (OA_C.current_values state)) = Some [::true]) in Value.
 exists state. split; [exact Root|]. exact (Some_inj Value).
Qed.

Theorem nutcore_evaluation_alu_assertion choices phase previous sample resetting states :
 OA_R.eval_module choices phase 1 [::lo_module_0] (N.of_nat 0) [::]
   previous sample resetting = Some states ->
 lo_assert_backend_exu_alu_assert_99 choices phase states.
Proof.
 move=> Run. have [state [Root Value]] :=
   nutcore_evaluation_alu_value choices phase previous sample resetting states Run.
 unfold lo_assert_backend_exu_alu_assert_99.
 apply (proj2 (instance_free_all_instances_at_root (N.of_nat 0) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 99 choices phase lo_assert_99_enable
   lo_assert_99_predicate states nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> _. unfold OA_P.expr_true. split.
 - exact alu_assert99_canonical_predicate_type.
 - change (Some (Store.acc (N.of_nat 45520) (OA_C.current_values state)) = Some [::true]).
   by rewrite Value.
Qed.

Theorem nutcore_assert99 : forall choices inputs result,
 generated_lo_run choices inputs = Some result ->
 lo_assumptions_along choices inputs ->
 lo_assert_backend_exu_alu_assert_99 choices (OA_R.observation_phase inputs)
   (OA_C.final_state result).
Proof.
 move=> choices inputs result Run _.
 eapply (successful_run_observation choices (N.of_nat 0) [::lo_module_0] inputs result
   (fun phase states => lo_assert_backend_exu_alu_assert_99 choices phase states)); [|exact Run].
 move=> phase previous sample resetting states Evaluation.
 exact (nutcore_evaluation_alu_assertion choices phase previous sample resetting states Evaluation).
Qed.

Print Assumptions nutcore_evaluation_alu_value.
Print Assumptions nutcore_evaluation_alu_assertion.
Print Assumptions nutcore_assert99.
