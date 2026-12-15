From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion.
Module DUTIssueControlBindings.




Strategy -100 [nut_pending nut_initial_known].
Definition func_driver_body : fexpr VarOrder.T := (@Eref VarOrder.T (7593%num)).
Definition func_decl_prefix := take 56038 lo_module_0_stmts.
Definition func_decl_suffix := drop 56039 lo_module_0_stmts.
Lemma func_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 56038 = @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (7594%num) 7 (1298%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma func_decl_bound : 56038 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma func_decl_split : lo_module_0_stmts = func_decl_prefix ++ (@Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (7594%num) 7 (1298%num))) :: func_decl_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ func_decl_bound) func_decl_nth. reflexivity. Qed.
Definition func_drive_prefix := take 56766 lo_module_0_stmts.
Definition func_drive_suffix := drop 56767 lo_module_0_stmts.
Lemma func_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 56766 = @Sfcnct VarOrder.T (7594%num) func_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma func_drive_bound : 56766 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma func_drive_split : lo_module_0_stmts = func_drive_prefix ++ (@Sfcnct VarOrder.T (7594%num) func_driver_body) :: func_drive_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ func_drive_bound) func_drive_nth. reflexivity. Qed.
Lemma func_reg_member : (7594%num) \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma func_decl_before : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (7594%num)) func_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma func_decl_after : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (7594%num)) func_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma func_drive_after : all (register_outside (7594%num)) func_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma func_initial_known : (7594%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Definition fu_driver_body : fexpr VarOrder.T := (@Eref VarOrder.T (7595%num)).
Definition fu_decl_prefix := take 56037 lo_module_0_stmts.
Definition fu_decl_suffix := drop 56038 lo_module_0_stmts.
Lemma fu_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 56037 = @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (7596%num) 3 (1298%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma fu_decl_bound : 56037 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma fu_decl_split : lo_module_0_stmts = fu_decl_prefix ++ (@Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (7596%num) 3 (1298%num))) :: fu_decl_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ fu_decl_bound) fu_decl_nth. reflexivity. Qed.
Definition fu_drive_prefix := take 56765 lo_module_0_stmts.
Definition fu_drive_suffix := drop 56766 lo_module_0_stmts.
Lemma fu_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 56765 = @Sfcnct VarOrder.T (7596%num) fu_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma fu_drive_bound : 56765 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma fu_drive_split : lo_module_0_stmts = fu_drive_prefix ++ (@Sfcnct VarOrder.T (7596%num) fu_driver_body) :: fu_drive_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ fu_drive_bound) fu_drive_nth. reflexivity. Qed.
Lemma fu_reg_member : (7596%num) \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma fu_decl_before : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (7596%num)) fu_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fu_decl_after : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (7596%num)) fu_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fu_drive_after : all (register_outside (7596%num)) fu_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fu_initial_known : (7596%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Definition dest_driver_body : fexpr VarOrder.T := (@Eref VarOrder.T (7585%num)).
Definition dest_decl_prefix := take 56042 lo_module_0_stmts.
Definition dest_decl_suffix := drop 56043 lo_module_0_stmts.
Lemma dest_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 56042 = @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (7586%num) 5 (1298%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma dest_decl_bound : 56042 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma dest_decl_split : lo_module_0_stmts = dest_decl_prefix ++ (@Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (7586%num) 5 (1298%num))) :: dest_decl_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ dest_decl_bound) dest_decl_nth. reflexivity. Qed.
Definition dest_drive_prefix := take 56770 lo_module_0_stmts.
Definition dest_drive_suffix := drop 56771 lo_module_0_stmts.
Lemma dest_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 56770 = @Sfcnct VarOrder.T (7586%num) dest_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma dest_drive_bound : 56770 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma dest_drive_split : lo_module_0_stmts = dest_drive_prefix ++ (@Sfcnct VarOrder.T (7586%num) dest_driver_body) :: dest_drive_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ dest_drive_bound) dest_drive_nth. reflexivity. Qed.
Lemma dest_reg_member : (7586%num) \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma dest_decl_before : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (7586%num)) dest_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dest_decl_after : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (7586%num)) dest_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dest_drive_after : all (register_outside (7586%num)) dest_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dest_initial_known : (7586%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Definition wen_driver_body : fexpr VarOrder.T := (@Eref VarOrder.T (7587%num)).
Definition wen_decl_prefix := take 56041 lo_module_0_stmts.
Definition wen_decl_suffix := drop 56042 lo_module_0_stmts.
Lemma wen_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 56041 = @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (7588%num) 1 (1298%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma wen_decl_bound : 56041 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma wen_decl_split : lo_module_0_stmts = wen_decl_prefix ++ (@Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (7588%num) 1 (1298%num))) :: wen_decl_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ wen_decl_bound) wen_decl_nth. reflexivity. Qed.
Definition wen_drive_prefix := take 56769 lo_module_0_stmts.
Definition wen_drive_suffix := drop 56770 lo_module_0_stmts.
Lemma wen_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 56769 = @Sfcnct VarOrder.T (7588%num) wen_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma wen_drive_bound : 56769 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma wen_drive_split : lo_module_0_stmts = wen_drive_prefix ++ (@Sfcnct VarOrder.T (7588%num) wen_driver_body) :: wen_drive_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ wen_drive_bound) wen_drive_nth. reflexivity. Qed.
Lemma wen_reg_member : (7588%num) \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma wen_decl_before : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (7588%num)) wen_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma wen_decl_after : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (7588%num)) wen_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma wen_drive_after : all (register_outside (7588%num)) wen_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma wen_initial_known : (7588%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Definition control_equation_positions := [::56093;56092;56097;56096;56517;21899;56516;56521;56520].
Definition control_equation_statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_56093;lo_module_0_stmt_56092;lo_module_0_stmt_56097;lo_module_0_stmt_56096;lo_module_0_stmt_56517;lo_module_0_stmt_21899;lo_module_0_stmt_56516;lo_module_0_stmt_56521;lo_module_0_stmt_56520].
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
Definition control_frontier : seq (VarOrder.T*fgtyp) := [::(7594%num,Fuint 7);(7596%num,Fuint 3);(7586%num,Fuint 5);(7588%num,Fuint 1);(8336%num,Fuint 7);(8337%num,Fuint 3);(8332%num,Fuint 5);(8333%num,Fuint 1);(7966%num,Fuint 7);(41617%num,Fuint 7);(7967%num,Fuint 3);(7962%num,Fuint 5);(7963%num,Fuint 1)].
Lemma func_pending_frame : all (firrtl.LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (7594%num)) nut_pending.
Proof.
 apply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (7594%num) Member (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ func_initial_known)).
Qed.
Lemma fu_pending_frame : all (firrtl.LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (7596%num)) nut_pending.
Proof.
 apply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (7596%num) Member (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ fu_initial_known)).
Qed.
Lemma dest_pending_frame : all (firrtl.LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (7586%num)) nut_pending.
Proof.
 apply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (7586%num) Member (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ dest_initial_known)).
Qed.
Lemma wen_pending_frame : all (firrtl.LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (7588%num)) nut_pending.
Proof.
 apply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (7588%num) Member (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ wen_initial_known)).
Qed.
End DUTIssueControlBindings.
