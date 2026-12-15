From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalSnapshots LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic LoInputKeys LoEvalInputs DUTAdd64Cone DUTAdd64Membership OriginalALUAssertion.



Strategy -100 [nut_initial_known nut_pending].
Definition add64_selection_positions : seq nat := [::16999;17000;17001;17002;17003;17004;17005;17006;17007;17009;17010;17011;17012;17013;17014;17015;17018;17019;17021;17023;17028;17030;17031;17032;17033;17034;17035;17036;17037;17038;17039;17040;17041;17042;17043;17044;17045;17046;17047;17048;17049;17050;17051;17052;17053;17054;17055;17056;17059;17060;17061;17066;17128;17129;17130;17131;17134;17135;17136;17137;17138;17139].
Definition add64_selection_statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_16999;lo_module_0_stmt_17000;lo_module_0_stmt_17001;lo_module_0_stmt_17002;lo_module_0_stmt_17003;lo_module_0_stmt_17004;lo_module_0_stmt_17005;lo_module_0_stmt_17006;lo_module_0_stmt_17007;lo_module_0_stmt_17009;lo_module_0_stmt_17010;lo_module_0_stmt_17011;lo_module_0_stmt_17012;lo_module_0_stmt_17013;lo_module_0_stmt_17014;lo_module_0_stmt_17015;lo_module_0_stmt_17018;lo_module_0_stmt_17019;lo_module_0_stmt_17021;lo_module_0_stmt_17023;lo_module_0_stmt_17028;lo_module_0_stmt_17030;lo_module_0_stmt_17031;lo_module_0_stmt_17032;lo_module_0_stmt_17033;lo_module_0_stmt_17034;lo_module_0_stmt_17035;lo_module_0_stmt_17036;lo_module_0_stmt_17037;lo_module_0_stmt_17038;lo_module_0_stmt_17039;lo_module_0_stmt_17040;lo_module_0_stmt_17041;lo_module_0_stmt_17042;lo_module_0_stmt_17043;lo_module_0_stmt_17044;lo_module_0_stmt_17045;lo_module_0_stmt_17046;lo_module_0_stmt_17047;lo_module_0_stmt_17048;lo_module_0_stmt_17049;lo_module_0_stmt_17050;lo_module_0_stmt_17051;lo_module_0_stmt_17052;lo_module_0_stmt_17053;lo_module_0_stmt_17054;lo_module_0_stmt_17055;lo_module_0_stmt_17056;lo_module_0_stmt_17059;lo_module_0_stmt_17060;lo_module_0_stmt_17061;lo_module_0_stmt_17066;lo_module_0_stmt_17128;lo_module_0_stmt_17129;lo_module_0_stmt_17130;lo_module_0_stmt_17131;lo_module_0_stmt_17134;lo_module_0_stmt_17135;lo_module_0_stmt_17136;lo_module_0_stmt_17137;lo_module_0_stmt_17138;lo_module_0_stmt_17139].
Lemma add64_selection_slice :
 map (nth (@Sskip VarOrder.T) lo_module_0_stmts) add64_selection_positions = add64_selection_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma add64_selection_bounds :
 all (fun i => i < size lo_module_0_stmts) add64_selection_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma add64_selection_member statement :
 List.In statement add64_selection_statements -> List.In statement lo_module_0_stmts.
Proof.
 rewrite <- add64_selection_slice. apply selected_nth_member. intros i Member.
 exact (@LoFormalNodeEquations.LoFormalNodeEquations.all_list_member nat
 (fun i => i < size lo_module_0_stmts) add64_selection_positions i add64_selection_bounds Member).
Qed.
Lemma add64_selection_node statement :
 List.In statement add64_selection_statements -> exists sink body,
 statement = @Snode VarOrder.T sink body.
Proof.
 cbn [add64_selection_statements].
 intros Member. repeat destruct Member as [E|Member]; try contradiction;
 subst statement; do 2 eexists; reflexivity.
Qed.
Definition add64_selection_equations choices phase types store :=
 List.Forall (dut_add64_node_equation choices phase [::] types store) add64_selection_statements.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids.
Theorem add64_selection_evaluation choices phase previous sample resetting states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (N.of_nat 0) [::]
 previous sample resetting = Some states ->
 exists state types, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 add64_selection_equations choices phase types (firrtl.LoCircuit.LoCircuit.current_values state).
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
 unfold add64_selection_equations. apply List.Forall_forall.
 move=> statement Member.
 have [sink [body Equal]] := add64_selection_node statement Member.
 subst statement. change (LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation
 choices phase [::] types (firrtl.LoCircuit.LoCircuit.current_values state) sink body).
 apply Equations. apply snode_is_pending. exact (add64_selection_member _ Member).
Qed.
Print Assumptions add64_selection_evaluation.
