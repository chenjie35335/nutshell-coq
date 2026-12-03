From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion.
Module WBUInstructionBindings.
Module C := LoCircuit.LoCircuit.
Module E := LoRFRegisterFacts.LoRFRegisterFacts.
Module N := LoFormalNodeEquations.LoFormalNodeEquations.
Module S := LoFormalExecutionFacts.LoFormalExecutionFacts.
Strategy -100 [nut_pending nut_initial_known].
Definition instruction_driver_body : fexpr VarOrder.T := (@Eref VarOrder.T (7565%num)).
Definition instruction_decl_prefix := take 56113 lo_module_0_stmts.
Definition instruction_decl_suffix := drop 56114 lo_module_0_stmts.
Lemma instruction_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 56113 = @Sreg VarOrder.T (E.inactive_self_register (7566%num) 64 (1298%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma instruction_decl_bound : 56113 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma instruction_decl_split : lo_module_0_stmts = instruction_decl_prefix ++ (@Sreg VarOrder.T (E.inactive_self_register (7566%num) 64 (1298%num))) :: instruction_decl_suffix.
Proof. rewrite (E.nth_split _ (@Sskip VarOrder.T) _ _ instruction_decl_bound) instruction_decl_nth. reflexivity. Qed.
Definition instruction_drive_prefix := take 56780 lo_module_0_stmts.
Definition instruction_drive_suffix := drop 56781 lo_module_0_stmts.
Lemma instruction_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 56780 = @Sfcnct VarOrder.T (7566%num) instruction_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma instruction_drive_bound : 56780 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma instruction_drive_split : lo_module_0_stmts = instruction_drive_prefix ++ (@Sfcnct VarOrder.T (7566%num) instruction_driver_body) :: instruction_drive_suffix.
Proof. rewrite (E.nth_split _ (@Sskip VarOrder.T) _ _ instruction_drive_bound) instruction_drive_nth. reflexivity. Qed.
Lemma instruction_reg_member : (7566%num) \in C.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma instruction_decl_before : all (E.reg_outside (7566%num)) instruction_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma instruction_decl_after : all (E.reg_outside (7566%num)) instruction_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma instruction_drive_after : all (register_outside (7566%num)) instruction_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma instruction_initial_known : (7566%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Definition control_equation_positions := [::56175;56475;21760;56556].
Definition control_equation_statements : seq C.stmt := [::lo_module_0_stmt_56175;lo_module_0_stmt_56475;lo_module_0_stmt_21760;lo_module_0_stmt_56556].
Lemma control_equation_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) control_equation_positions = control_equation_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_bounds : all (fun n => n < size lo_module_0_stmts) control_equation_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_filter : all (fun st => match st with
 | Sskip | Swire _ _ | Sreg _ => false | Sfcnct v _ | Sinvalid v => ~~(v \in C.reg_ids lo_module_0_stmts)
 | _ => true end) control_equation_statements = true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_member st : List.In st control_equation_statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -control_equation_slice. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (N.all_list_member _ _ _ _ control_equation_bounds Member).
Qed.
Local Opaque lo_module_0_stmts C.reg_ids.
Lemma control_equation_pending st : List.In st control_equation_statements -> List.In st (C.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold C.pending. apply List.filter_In. split; first exact (control_equation_member _ Member).
 exact (N.all_list_member _ _ _ _ control_equation_filter Member).
Qed.
Definition control_frontier : seq (VarOrder.T*fgtyp) := [::(7566%num,Fuint 64);(8317%num,Fuint 64);(7920%num,Fuint 64);(8008%num,Fuint 64);(7678%num,Fuint 64)].
Lemma instruction_pending_frame : all (S.outside_targets (7566%num)) nut_pending.
Proof.
 apply N.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (7566%num) Member (N.mem_to_list_in _ _ instruction_initial_known)).
Qed.
End WBUInstructionBindings.
