From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalSnapshots
 LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LSUClassificationCone LSUTypeEnvironment
 NutCoreStatic LoInputKeys LoRunObservation LoRootInstances LoEvalInputs.

Module OL_C := LoCircuit.LoCircuit.
Module OL_R := LoFormalCircuit.LoFormalCircuit.
Module OL_P := LoFormalVerification.LoFormalVerification.
Module OL_S := LoFormalSnapshots.LoFormalSnapshots.
Module OL_N := LoFormalNodeEquations.LoFormalNodeEquations.
Strategy -100 [nut_initial_known nut_pending].

Lemma lsu_top_lookup :
 OL_C.find_module (N.of_nat 0) [::lo_module_0] =
 Some (@FInmod VarOrder.T (N.of_nat 0) lo_module_0_ports lo_module_0_stmts).
Proof. reflexivity. Qed.
Lemma lsu_port_identifiers_unique : uniq (map OL_C.port_id lo_module_0_ports) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lsu_instance_free : instance_free lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lsu_cone_positions_valid : all (fun n => n < size lo_module_0_stmts) lsu_cone_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lsu_nth_member {A} (default : A) xs n :
 n < size xs -> List.In (nth default xs n) xs.
Proof.
 revert n. induction xs as [|head rest IH]; intros [|n] Bound; try discriminate.
 - left. reflexivity.
 - right. apply IH. exact Bound.
Qed.
Lemma lsu_cone_member_is_in_module statement :
 List.In statement lsu_cone_stmts -> List.In statement lo_module_0_stmts.
Proof.
 rewrite <- lsu_cone_actual_ast. move=> Member.
 apply List.in_map_iff in Member as [position [Equal Position]]. subst statement.
 apply lsu_nth_member. exact (input_all_member _ _ lsu_cone_positions_valid position Position).
Qed.
Lemma lsu_cone_member_is_node statement :
 List.In statement lsu_cone_stmts -> exists sink body, statement = @Snode VarOrder.T sink body.
Proof.
 move=> Member. cbn [lsu_cone_stmts] in Member.
 repeat destruct Member as [Equal|Member]; try contradiction;
 subst statement; do 2 eexists; reflexivity.
Qed.
Lemma lsu_snode_is_pending statements sink body :
 List.In (@Snode VarOrder.T sink body) statements ->
 List.In (@Snode VarOrder.T sink body) (OL_C.pending statements).
Proof. move=> Member. unfold OL_C.pending. apply List.filter_In. split; [exact Member|reflexivity]. Qed.
Lemma lsu_cone_member_is_pending sink body :
 List.In (@Snode VarOrder.T sink body) lsu_cone_stmts ->
 List.In (@Snode VarOrder.T sink body) (OL_C.pending lo_module_0_stmts).
Proof. move=> Member. apply lsu_snode_is_pending. exact (lsu_cone_member_is_in_module _ Member). Qed.

Lemma lsu_valid_initial_type :
 TE.vtyp (41573%num) (OL_C.type_env lo_module_0_ports lo_module_0_stmts) = Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma lsu_all_filter {A} (p q : A -> bool) xs :
 all p xs = true -> all p (filter q xs) = true.
Proof.
 induction xs as [|head rest IH]; [reflexivity|].
 move/andP => [Head Rest]. cbn [filter]. case: (q head); [cbn [all]; rewrite Head (IH Rest)|exact (IH Rest)]. reflexivity.
Qed.
Lemma lsu_valid_outside_all_nodes :
 all (type_node_outside (41573%num)) lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lsu_valid_outside_pending_nodes :
 all (type_node_outside (41573%num)) (OL_C.pending lo_module_0_stmts) = true.
Proof. unfold OL_C.pending. apply lsu_all_filter. exact lsu_valid_outside_all_nodes. Qed.
Lemma lsu_type_from_find identifier first second :
 TE.find identifier first = TE.find identifier second -> TE.vtyp identifier first = TE.vtyp identifier second.
Proof. unfold TE.vtyp. move=> Equal. rewrite Equal. reflexivity. Qed.

Local Opaque lo_module_0_stmts OL_C.pending OL_C.reg_ids.
Local Opaque List.In OL_N.targets_disjoint_known OL_N.pending_targets.
Local Opaque LoVerification.LoVerification.complete_types OL_C.type_env TE.vtyp LoFirrtl.type_of_fexpr.

Theorem nutcore_evaluation_lsu_value choices phase previous sample resetting states :
 OL_R.eval_module choices phase 1 [::lo_module_0] (N.of_nat 0) [::]
 previous sample resetting = Some states ->
 exists state, OL_C.state_at [::] states = Some state /\
 Store.acc (44908%num) (OL_C.current_values state) = [::true].
Proof.
 move=> Run.
 have Valid : OL_C.valid_sample lo_module_0_ports sample = true.
 { eapply successful_eval_valid_sample; [exact lsu_top_lookup|exact Run]. }
 pose proof (@targets_disjoint_valid_sample nut_pending lo_module_0_ports sample
 (NSC.reg_ids lo_module_0_stmts)) as Transport.
 specialize (Transport lsu_port_identifiers_unique).
 specialize (Transport Valid).
 specialize (Transport nut_pending_targets_disjoint_initial_known).
 rename Transport into Disjoint.
 have [state [Root Snapshot]] := OL_S.eval_module_settlement_snapshot choices phase 1
 [::lo_module_0] (N.of_nat 0) [::] previous sample resetting states Run.
 destruct Snapshot as [actual_ports [actual_statements [initial_store [initial_regs
 [final_types [final_known [children [Actual [Initialize Settle]]]]]]]]].
 rewrite lsu_top_lookup in Actual.
 have ModuleEqual := Some_inj Actual.
 have PortsEqual := f_equal (fun m : OL_C.modul => match m with FInmod _ ps _ | FExmod _ ps _ => ps end) ModuleEqual.
 have StatementsEqual := f_equal (fun m : OL_C.modul => match m with FInmod _ _ ss | FExmod _ _ ss => ss end) ModuleEqual.
 change (lo_module_0_ports = actual_ports) in PortsEqual.
 change (lo_module_0_stmts = actual_statements) in StatementsEqual.
 subst actual_ports actual_statements.
 have TypeFrame : TE.find (41573%num) final_types =
 TE.find (41573%num) (OL_C.type_env lo_module_0_ports lo_module_0_stmts).
 { eapply lsu_settle_type_frame; [exact Settle|exact lsu_valid_outside_pending_nodes]. }
 have ValidType : TE.vtyp (41573%num) final_types = Fuint 1.
 { rewrite (lsu_type_from_find _ _ _ TypeFrame). exact lsu_valid_initial_type. }
 have Cone : lsu_cone_equations choices phase [::] final_types (OL_C.current_values state).
 { unfold lsu_cone_equations. apply List.Forall_forall. move=> statement Member.
   have [sink [body Equal]] := lsu_cone_member_is_node statement Member.
   subst statement. change (OL_N.final_node_equation choices phase [::] final_types
    (OL_C.current_values state) sink body).
   eapply OL_N.successful_settle_node_equations;
    [exact Settle|exact nut_pending_targets_nodup|exact Disjoint|].
   exact (lsu_cone_member_is_pending sink body Member). }
 have [_ Value] := lsu_classification_from_actual_driver_equations choices phase [::]
 final_types (OL_C.current_values state) ValidType Cone.
 change (Some (Store.acc (44908%num) (OL_C.current_values state)) = Some [::true]) in Value.
 exists state. split; [exact Root|exact (Some_inj Value)].
Qed.

Theorem nutcore_evaluation_lsu_assertion choices phase previous sample resetting states :
 OL_R.eval_module choices phase 1 [::lo_module_0] (N.of_nat 0) [::]
 previous sample resetting = Some states ->
 lo_assert_backend_exu_lsu_assert_98 choices phase states.
Proof.
 move=> Run. have [state [Root Value]] :=
 nutcore_evaluation_lsu_value choices phase previous sample resetting states Run.
 unfold lo_assert_backend_exu_lsu_assert_98.
 apply (proj2 (instance_free_all_instances_at_root (N.of_nat 0) [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 98 choices phase lo_assert_98_enable
 lo_assert_98_predicate states lsu_top_lookup lsu_instance_free)).
 rewrite Root. move=> _. unfold OL_P.expr_true. split.
 - exact lsu_assert98_canonical_predicate_type.
 - change (Some (Store.acc (44908%num) (OL_C.current_values state)) = Some [::true]).
   by rewrite Value.
Qed.

Theorem nutcore_assert98 : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 lo_assert_backend_exu_lsu_assert_98 choices (OL_R.observation_phase inputs) (OL_C.final_state result).
Proof.
 move=> choices inputs result Run _.
 eapply (successful_run_observation choices (N.of_nat 0) [::lo_module_0] inputs result
 (fun phase states => lo_assert_backend_exu_lsu_assert_98 choices phase states)); [|exact Run].
 move=> phase previous sample resetting states Evaluation.
 exact (nutcore_evaluation_lsu_assertion choices phase previous sample resetting states Evaluation).
Qed.
Print Assumptions nutcore_evaluation_lsu_value.
Print Assumptions nutcore_evaluation_lsu_assertion.
Print Assumptions nutcore_assert98.
