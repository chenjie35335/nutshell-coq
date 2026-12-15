From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion.
Module IBFCarryHalfwordBindings.




Strategy -100 [nut_pending nut_initial_known].
Definition pc_driver_body : fexpr VarOrder.T := (@Eref VarOrder.T (51283%num)).
Definition pc_decl_prefix := take 9710 lo_module_0_stmts.
Definition pc_decl_suffix := drop 9711 lo_module_0_stmts.
Lemma pc_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 9710 = @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (51284%num) 16 (46572%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma pc_decl_bound : 9710 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma pc_decl_split : lo_module_0_stmts = pc_decl_prefix ++ (@Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (51284%num) 16 (46572%num))) :: pc_decl_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ pc_decl_bound) pc_decl_nth. reflexivity. Qed.
Definition pc_drive_prefix := take 10024 lo_module_0_stmts.
Definition pc_drive_suffix := drop 10025 lo_module_0_stmts.
Lemma pc_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 10024 = @Sfcnct VarOrder.T (51284%num) pc_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma pc_drive_bound : 10024 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma pc_drive_split : lo_module_0_stmts = pc_drive_prefix ++ (@Sfcnct VarOrder.T (51284%num) pc_driver_body) :: pc_drive_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ pc_drive_bound) pc_drive_nth. reflexivity. Qed.
Lemma pc_reg_member : (51284%num) \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma pc_decl_before : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (51284%num)) pc_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma pc_decl_after : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (51284%num)) pc_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma pc_drive_after : all (register_outside (51284%num)) pc_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma pc_initial_known : (51284%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Definition control_equation_positions := [::9849;9867;9892;9898;9864;9871;9895;9902;9926;9935;9944].
Definition control_equation_statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_9849;lo_module_0_stmt_9867;lo_module_0_stmt_9892;lo_module_0_stmt_9898;lo_module_0_stmt_9864;lo_module_0_stmt_9871;lo_module_0_stmt_9895;lo_module_0_stmt_9902;lo_module_0_stmt_9926;lo_module_0_stmt_9935;lo_module_0_stmt_9944].
Lemma control_equation_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) control_equation_positions = control_equation_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_bounds : all (fun n => n < size lo_module_0_stmts) control_equation_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_filter : all (fun st => match st with
 | Sskip | Swire _ _ | Sreg _ => false | Sfcnct v _ | Sinvalid v => ~~(v \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end) control_equation_statements = true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_member st : List.In st control_equation_statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -control_equation_slice. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ control_equation_bounds Member).
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids.
Lemma control_equation_pending st : List.In st control_equation_statements -> List.In st (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact (control_equation_member _ Member).
 exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ control_equation_filter Member).
Qed.

Lemma pc_pending_frame : all (firrtl.LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (51284%num)) nut_pending.
Proof.
 apply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (51284%num) Member (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ pc_initial_known)).
Qed.
End IBFCarryHalfwordBindings.
