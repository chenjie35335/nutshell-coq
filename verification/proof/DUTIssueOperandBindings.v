From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion.
Module DUTIssueOperandBindings.




Strategy -100 [nut_pending nut_initial_known].
Definition left_driver_body : fexpr VarOrder.T := (@Eref VarOrder.T (7573%num)).
Definition left_decl_prefix := take 56048 lo_module_0_stmts.
Definition left_decl_suffix := drop 56049 lo_module_0_stmts.
Lemma left_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 56048 = @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (7574%num) 64 (1298%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma left_decl_bound : 56048 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma left_decl_split : lo_module_0_stmts = left_decl_prefix ++ (@Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (7574%num) 64 (1298%num))) :: left_decl_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ left_decl_bound) left_decl_nth. reflexivity. Qed.
Definition left_drive_prefix := take 56776 lo_module_0_stmts.
Definition left_drive_suffix := drop 56777 lo_module_0_stmts.
Lemma left_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 56776 = @Sfcnct VarOrder.T (7574%num) left_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma left_drive_bound : 56776 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma left_drive_split : lo_module_0_stmts = left_drive_prefix ++ (@Sfcnct VarOrder.T (7574%num) left_driver_body) :: left_drive_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ left_drive_bound) left_drive_nth. reflexivity. Qed.
Lemma left_reg_member : (7574%num) \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma left_decl_before : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (7574%num)) left_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma left_decl_after : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (7574%num)) left_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma left_drive_after : all (register_outside (7574%num)) left_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma left_initial_known : (7574%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Definition right_driver_body : fexpr VarOrder.T := (@Eref VarOrder.T (7571%num)).
Definition right_decl_prefix := take 56049 lo_module_0_stmts.
Definition right_decl_suffix := drop 56050 lo_module_0_stmts.
Lemma right_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 56049 = @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (7572%num) 64 (1298%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma right_decl_bound : 56049 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma right_decl_split : lo_module_0_stmts = right_decl_prefix ++ (@Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (7572%num) 64 (1298%num))) :: right_decl_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ right_decl_bound) right_decl_nth. reflexivity. Qed.
Definition right_drive_prefix := take 56777 lo_module_0_stmts.
Definition right_drive_suffix := drop 56778 lo_module_0_stmts.
Lemma right_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 56777 = @Sfcnct VarOrder.T (7572%num) right_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma right_drive_bound : 56777 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma right_drive_split : lo_module_0_stmts = right_drive_prefix ++ (@Sfcnct VarOrder.T (7572%num) right_driver_body) :: right_drive_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ right_drive_bound) right_drive_nth. reflexivity. Qed.
Lemma right_reg_member : (7572%num) \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma right_decl_before : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (7572%num)) right_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma right_decl_after : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (7572%num)) right_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma right_drive_after : all (register_outside (7572%num)) right_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma right_initial_known : (7572%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Definition control_equation_positions := [::56103;56104].
Definition control_equation_statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_56103;lo_module_0_stmt_56104].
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
Definition control_frontier : seq (VarOrder.T*fgtyp) := [::(7574%num,Fuint 64);(8326%num,Fuint 64);(7572%num,Fuint 64);(8325%num,Fuint 64)].
Lemma left_pending_frame : all (firrtl.LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (7574%num)) nut_pending.
Proof.
 apply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (7574%num) Member (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ left_initial_known)).
Qed.
Lemma right_pending_frame : all (firrtl.LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (7572%num)) nut_pending.
Proof.
 apply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (7572%num) Member (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ right_initial_known)).
Qed.
End DUTIssueOperandBindings.
