From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalSnapshots LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic LoInputKeys LoEvalInputs DUTAdd64Cone DUTAdd64Membership OriginalALUAssertion.
Module AMC := LoCircuit.LoCircuit.
Module AMR := LoFormalCircuit.LoFormalCircuit.
Module AMS := LoFormalSnapshots.LoFormalSnapshots.
Strategy -100 [nut_initial_known nut_pending].
Definition reference_add_positions : seq nat := [::24368;24369;24370;24371;24372;24373;24374;24375;24376;24377;24378;24379;24380;24381;24382;24383;24384;24385;24386;24387;24388;24389;24390;24391;24392;24393;24394;24395;24396;24397;24398;24399;24400;24401;24402;24403;24404;24405;24406;24407;24408;24409;24410;24411;24412;24413;24414;24415;24416;24417;24418;24419;24420;24421;24422;24423;24424;24425;24426;24427;24428;24429;24430;24431;28706;28707;28708;28709;28710;28711;28712;28713;28714;28715;28716;28717;28718;28719;28720;28721;28722;28723;28724;28725;28726;28727;28728;28729;28730;28731;28732;28733;28734;28735;28736;28737;31248;31249;31250;31251].
Definition reference_add_statements : seq AMC.stmt := [::lo_module_0_stmt_24368;lo_module_0_stmt_24369;lo_module_0_stmt_24370;lo_module_0_stmt_24371;lo_module_0_stmt_24372;lo_module_0_stmt_24373;lo_module_0_stmt_24374;lo_module_0_stmt_24375;lo_module_0_stmt_24376;lo_module_0_stmt_24377;lo_module_0_stmt_24378;lo_module_0_stmt_24379;lo_module_0_stmt_24380;lo_module_0_stmt_24381;lo_module_0_stmt_24382;lo_module_0_stmt_24383;lo_module_0_stmt_24384;lo_module_0_stmt_24385;lo_module_0_stmt_24386;lo_module_0_stmt_24387;lo_module_0_stmt_24388;lo_module_0_stmt_24389;lo_module_0_stmt_24390;lo_module_0_stmt_24391;lo_module_0_stmt_24392;lo_module_0_stmt_24393;lo_module_0_stmt_24394;lo_module_0_stmt_24395;lo_module_0_stmt_24396;lo_module_0_stmt_24397;lo_module_0_stmt_24398;lo_module_0_stmt_24399;lo_module_0_stmt_24400;lo_module_0_stmt_24401;lo_module_0_stmt_24402;lo_module_0_stmt_24403;lo_module_0_stmt_24404;lo_module_0_stmt_24405;lo_module_0_stmt_24406;lo_module_0_stmt_24407;lo_module_0_stmt_24408;lo_module_0_stmt_24409;lo_module_0_stmt_24410;lo_module_0_stmt_24411;lo_module_0_stmt_24412;lo_module_0_stmt_24413;lo_module_0_stmt_24414;lo_module_0_stmt_24415;lo_module_0_stmt_24416;lo_module_0_stmt_24417;lo_module_0_stmt_24418;lo_module_0_stmt_24419;lo_module_0_stmt_24420;lo_module_0_stmt_24421;lo_module_0_stmt_24422;lo_module_0_stmt_24423;lo_module_0_stmt_24424;lo_module_0_stmt_24425;lo_module_0_stmt_24426;lo_module_0_stmt_24427;lo_module_0_stmt_24428;lo_module_0_stmt_24429;lo_module_0_stmt_24430;lo_module_0_stmt_24431;lo_module_0_stmt_28706;lo_module_0_stmt_28707;lo_module_0_stmt_28708;lo_module_0_stmt_28709;lo_module_0_stmt_28710;lo_module_0_stmt_28711;lo_module_0_stmt_28712;lo_module_0_stmt_28713;lo_module_0_stmt_28714;lo_module_0_stmt_28715;lo_module_0_stmt_28716;lo_module_0_stmt_28717;lo_module_0_stmt_28718;lo_module_0_stmt_28719;lo_module_0_stmt_28720;lo_module_0_stmt_28721;lo_module_0_stmt_28722;lo_module_0_stmt_28723;lo_module_0_stmt_28724;lo_module_0_stmt_28725;lo_module_0_stmt_28726;lo_module_0_stmt_28727;lo_module_0_stmt_28728;lo_module_0_stmt_28729;lo_module_0_stmt_28730;lo_module_0_stmt_28731;lo_module_0_stmt_28732;lo_module_0_stmt_28733;lo_module_0_stmt_28734;lo_module_0_stmt_28735;lo_module_0_stmt_28736;lo_module_0_stmt_28737;lo_module_0_stmt_31248;lo_module_0_stmt_31249;lo_module_0_stmt_31250;lo_module_0_stmt_31251].
Lemma reference_add_slice :
 map (nth (@Sskip VarOrder.T) lo_module_0_stmts) reference_add_positions = reference_add_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_add_bounds :
 all (fun i => i < size lo_module_0_stmts) reference_add_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_add_member statement :
 List.In statement reference_add_statements -> List.In statement lo_module_0_stmts.
Proof.
 rewrite <- reference_add_slice. apply selected_nth_member. intros i Member.
 exact (@LoFormalNodeEquations.LoFormalNodeEquations.all_list_member nat
 (fun i => i < size lo_module_0_stmts) reference_add_positions i reference_add_bounds Member).
Qed.
Lemma reference_add_node statement :
 List.In statement reference_add_statements -> exists sink body,
 statement = @Snode VarOrder.T sink body.
Proof.
 cbn [reference_add_statements].
 intros Member. repeat destruct Member as [E|Member]; try contradiction;
 subst statement; do 2 eexists; reflexivity.
Qed.
Definition reference_add_equations choices phase types store :=
 List.Forall (dut_add64_node_equation choices phase [::] types store) reference_add_statements.
Local Opaque lo_module_0_stmts AMC.pending AMC.reg_ids.
Theorem reference_add_evaluation choices phase previous sample resetting states :
 AMR.eval_module choices phase 1 [::lo_module_0] (N.of_nat 0) [::]
 previous sample resetting = Some states ->
 exists state types, AMC.state_at [::] states = Some state /\
 reference_add_equations choices phase types (AMC.current_values state).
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
 unfold reference_add_equations. apply List.Forall_forall.
 move=> statement Member.
 have [sink [body Equal]] := reference_add_node statement Member.
 subst statement. change (LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation
 choices phase [::] types (AMC.current_values state) sink body).
 apply Equations. apply snode_is_pending. exact (reference_add_member _ Member).
Qed.
Print Assumptions reference_add_evaluation.
