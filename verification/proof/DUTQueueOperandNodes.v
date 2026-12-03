From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalSnapshots LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic LoInputKeys LoEvalInputs DUTAdd64Cone DUTAdd64Membership OriginalALUAssertion.
Module AMC := LoCircuit.LoCircuit.
Module AMR := LoFormalCircuit.LoFormalCircuit.
Module AMS := LoFormalSnapshots.LoFormalSnapshots.
Strategy -100 [nut_initial_known nut_pending].
Definition queue_operand_positions : seq nat := [::63401;63397;63385;63381;63402;63403;63404;64405;63398;63399;63400;64404;63386;63387;63388;64401;63382;63383;63384;64400].
Definition queue_operand_statements : seq AMC.stmt := [::lo_module_0_stmt_63401;lo_module_0_stmt_63397;lo_module_0_stmt_63385;lo_module_0_stmt_63381;lo_module_0_stmt_63402;lo_module_0_stmt_63403;lo_module_0_stmt_63404;lo_module_0_stmt_64405;lo_module_0_stmt_63398;lo_module_0_stmt_63399;lo_module_0_stmt_63400;lo_module_0_stmt_64404;lo_module_0_stmt_63386;lo_module_0_stmt_63387;lo_module_0_stmt_63388;lo_module_0_stmt_64401;lo_module_0_stmt_63382;lo_module_0_stmt_63383;lo_module_0_stmt_63384;lo_module_0_stmt_64400].
Lemma queue_operand_slice :
 map (nth (@Sskip VarOrder.T) lo_module_0_stmts) queue_operand_positions = queue_operand_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma queue_operand_bounds :
 all (fun i => i < size lo_module_0_stmts) queue_operand_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma queue_operand_member statement :
 List.In statement queue_operand_statements -> List.In statement lo_module_0_stmts.
Proof.
 rewrite <- queue_operand_slice. apply selected_nth_member. intros i Member.
 exact (@LoFormalNodeEquations.LoFormalNodeEquations.all_list_member nat
 (fun i => i < size lo_module_0_stmts) queue_operand_positions i queue_operand_bounds Member).
Qed.
Lemma queue_operand_node statement :
 List.In statement queue_operand_statements -> exists sink body,
 statement = @Snode VarOrder.T sink body.
Proof.
 cbn [queue_operand_statements].
 intros Member. repeat destruct Member as [E|Member]; try contradiction;
 subst statement; do 2 eexists; reflexivity.
Qed.
Definition queue_operand_equations choices phase types store :=
 List.Forall (dut_add64_node_equation choices phase [::] types store) queue_operand_statements.
Local Opaque lo_module_0_stmts AMC.pending AMC.reg_ids.
Theorem queue_operand_evaluation choices phase previous sample resetting states :
 AMR.eval_module choices phase 1 [::lo_module_0] (N.of_nat 0) [::]
 previous sample resetting = Some states ->
 exists state types, AMC.state_at [::] states = Some state /\
 queue_operand_equations choices phase types (AMC.current_values state).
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
 unfold queue_operand_equations. apply List.Forall_forall.
 move=> statement Member.
 have [sink [body Equal]] := queue_operand_node statement Member.
 subst statement. change (LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation
 choices phase [::] types (AMC.current_values state) sink body).
 apply Equations. apply snode_is_pending. exact (queue_operand_member _ Member).
Qed.
Print Assumptions queue_operand_evaluation.
