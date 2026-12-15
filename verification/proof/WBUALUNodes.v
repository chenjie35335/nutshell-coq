From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalSnapshots LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic LoInputKeys LoEvalInputs DUTAdd64Cone DUTAdd64Membership OriginalALUAssertion.



Strategy -100 [nut_initial_known nut_pending].
Definition wbu_alu_selection_positions : seq nat := [::55734;55735;55736;55737;55738;55756].
Definition wbu_alu_selection_statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_55734;lo_module_0_stmt_55735;lo_module_0_stmt_55736;lo_module_0_stmt_55737;lo_module_0_stmt_55738;lo_module_0_stmt_55756].
Lemma wbu_alu_selection_slice :
 map (nth (@Sskip VarOrder.T) lo_module_0_stmts) wbu_alu_selection_positions = wbu_alu_selection_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma wbu_alu_selection_bounds :
 all (fun i => i < size lo_module_0_stmts) wbu_alu_selection_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma wbu_alu_selection_member statement :
 List.In statement wbu_alu_selection_statements -> List.In statement lo_module_0_stmts.
Proof.
 rewrite <- wbu_alu_selection_slice. apply selected_nth_member. intros i Member.
 exact (@LoFormalNodeEquations.LoFormalNodeEquations.all_list_member nat
 (fun i => i < size lo_module_0_stmts) wbu_alu_selection_positions i wbu_alu_selection_bounds Member).
Qed.
Lemma wbu_alu_selection_node statement :
 List.In statement wbu_alu_selection_statements -> exists sink body,
 statement = @Snode VarOrder.T sink body.
Proof.
 cbn [wbu_alu_selection_statements].
 intros Member. repeat destruct Member as [E|Member]; try contradiction;
 subst statement; do 2 eexists; reflexivity.
Qed.
Definition wbu_alu_selection_equations choices phase types store :=
 List.Forall (dut_add64_node_equation choices phase [::] types store) wbu_alu_selection_statements.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids.
Theorem wbu_alu_selection_evaluation choices phase previous sample resetting states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (N.of_nat 0) [::]
 previous sample resetting = Some states ->
 exists state types, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 wbu_alu_selection_equations choices phase types (firrtl.LoCircuit.LoCircuit.current_values state).
Proof.
 move=> Run.
 have Valid : firrtl.LoCircuit.LoCircuit.valid_sample lo_module_0_ports sample = true.
 { eapply successful_eval_valid_sample; [exact nutcore_top_lookup|exact Run]. }
 have Disjoint := targets_disjoint_valid_sample _ _ _ _
 nutcore_port_identifiers_unique Valid nut_pending_targets_disjoint_initial_known.
 have [state [types [Root Equations]]] :=
 firrtl.LoFormalSnapshots.LoFormalSnapshots.eval_module_node_equations choices phase 1 [::lo_module_0] (N.of_nat 0)
 [::] previous sample resetting states lo_module_0_ports lo_module_0_stmts
 nutcore_top_lookup Run nut_pending_targets_nodup Disjoint.
 exists state,types. split; first exact Root.
 unfold wbu_alu_selection_equations. apply List.Forall_forall.
 move=> statement Member.
 have [sink [body Equal]] := wbu_alu_selection_node statement Member.
 subst statement. change (LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation
 choices phase [::] types (firrtl.LoCircuit.LoCircuit.current_values state) sink body).
 apply Equations. apply snode_is_pending. exact (wbu_alu_selection_member _ Member).
Qed.
Print Assumptions wbu_alu_selection_evaluation.
