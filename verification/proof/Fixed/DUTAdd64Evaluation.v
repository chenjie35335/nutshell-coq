From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalSnapshots LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs.
From NutFixed Require Import DUTAdd64Cone UpdatedStatic.

Lemma add64_positions_bounded :
 all (fun i => i < size lo_module_0_stmts) dut_add64_cone_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma add64_member_actual statement :
 List.In statement dut_add64_cone_stmts -> List.In statement lo_module_0_stmts.
Proof.
 rewrite <- dut_add64_cone_is_actual_ast_slice.
 apply selected_nth_member. intros i Member.
 exact (@LoFormalNodeEquations.LoFormalNodeEquations.all_list_member nat (fun i => i < size lo_module_0_stmts) dut_add64_cone_positions i add64_positions_bounded Member).
Qed.

Strategy -100 [nut_initial_known nut_pending].
Lemma add64_member_node statement :
 List.In statement dut_add64_cone_stmts -> exists sink body,
 statement = @Snode VarOrder.T sink body.
Proof.
 cbn [dut_add64_cone_stmts].
 intros [E|[E|[E|[E|[E|[E|[E|[E|Empty]]]]]]]];
 try contradiction; subst statement; do 2 eexists; reflexivity.
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids.
Theorem add64_evaluation_equations choices phase previous sample resetting states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (N.of_nat 0) [::]
 previous sample resetting = Some states ->
 exists state types, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 dut_add64_driver_equations choices phase [::] types (firrtl.LoCircuit.LoCircuit.current_values state).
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
 unfold dut_add64_driver_equations. apply List.Forall_forall.
 move=> statement Member.
 have [sink [body Equal]] := add64_member_node statement Member.
 subst statement. change (LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation
 choices phase [::] types (firrtl.LoCircuit.LoCircuit.current_values state) sink body).
 apply Equations. apply snode_is_pending. exact (add64_member_actual _ Member).
Qed.
