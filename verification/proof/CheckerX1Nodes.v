From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalSnapshots LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic LoInputKeys LoEvalInputs DUTAdd64Cone DUTAdd64Membership OriginalALUAssertion.
Module AMC := LoCircuit.LoCircuit.
Module AMR := LoFormalCircuit.LoFormalCircuit.
Module AMS := LoFormalSnapshots.LoFormalSnapshots.
Strategy -100 [nut_initial_known nut_pending].
Definition checker_x1_positions : seq nat := [::16545;56285;55759].
Definition checker_x1_statements : seq AMC.stmt := [::lo_module_0_stmt_16545;lo_module_0_stmt_56285;lo_module_0_stmt_55759].
Lemma checker_x1_slice :
 map (nth (@Sskip VarOrder.T) lo_module_0_stmts) checker_x1_positions = checker_x1_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma checker_x1_bounds :
 all (fun i => i < size lo_module_0_stmts) checker_x1_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma checker_x1_member statement :
 List.In statement checker_x1_statements -> List.In statement lo_module_0_stmts.
Proof.
 rewrite <- checker_x1_slice. apply selected_nth_member. intros i Member.
 exact (@LoFormalNodeEquations.LoFormalNodeEquations.all_list_member nat
 (fun i => i < size lo_module_0_stmts) checker_x1_positions i checker_x1_bounds Member).
Qed.
Lemma checker_x1_node statement :
 List.In statement checker_x1_statements -> exists sink body,
 statement = @Snode VarOrder.T sink body.
Proof.
 cbn [checker_x1_statements].
 intros Member. repeat destruct Member as [E|Member]; try contradiction;
 subst statement; do 2 eexists; reflexivity.
Qed.
Definition checker_x1_equations choices phase types store :=
 List.Forall (dut_add64_node_equation choices phase [::] types store) checker_x1_statements.
Local Opaque lo_module_0_stmts AMC.pending AMC.reg_ids.
Theorem checker_x1_evaluation choices phase previous sample resetting states :
 AMR.eval_module choices phase 1 [::lo_module_0] (N.of_nat 0) [::]
 previous sample resetting = Some states ->
 exists state types, AMC.state_at [::] states = Some state /\
 checker_x1_equations choices phase types (AMC.current_values state).
Proof.
 move=> Run.
 have Valid : AMC.valid_sample lo_module_0_ports sample = true.
 { eapply successful_eval_valid_sample; [exact nutcore_top_lookup|exact Run]. }
 have Disjoint := targets_disjoint_valid_sample _ _ _ _
 nutcore_port_identifiers_unique Valid nut_pending_targets_disjoint_initial_known.
 have [state [types [Root Equations]]] :=
 AMS.eval_module_node_equations choices phase 1 [::lo_module_0] (N.of_nat 0)
 [::] previous sample resetting states lo_module_0_ports lo_module_0_stmts
 nutcore_top_lookup Run nut_pending_targets_nodup Disjoint.
 exists state,types. split; first exact Root.
 unfold checker_x1_equations. apply List.Forall_forall.
 move=> statement Member.
 have [sink [body Equal]] := checker_x1_node statement Member.
 subst statement. change (LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation
 choices phase [::] types (AMC.current_values state) sink body).
 apply Equations. apply snode_is_pending. exact (checker_x1_member _ Member).
Qed.
Print Assumptions checker_x1_evaluation.
