From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion.
Module DUTQueueSlot0Bindings.
Module C := LoCircuit.LoCircuit.
Module E := LoRFRegisterFacts.LoRFRegisterFacts.
Module N := LoFormalNodeEquations.LoFormalNodeEquations.
Module S := LoFormalExecutionFacts.LoFormalExecutionFacts.
Strategy -100 [nut_pending nut_initial_known].
Definition func_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (2%num)) (@Eref VarOrder.T (847%num)) (@Eref VarOrder.T (846%num))).
Definition func_decl_prefix := take 61868 lo_module_0_stmts.
Definition func_decl_suffix := drop 61869 lo_module_0_stmts.
Lemma func_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 61868 = @Sreg VarOrder.T (E.inactive_self_register (848%num) 7 (60%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma func_decl_bound : 61868 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma func_decl_split : lo_module_0_stmts = func_decl_prefix ++ (@Sreg VarOrder.T (E.inactive_self_register (848%num) 7 (60%num))) :: func_decl_suffix.
Proof. rewrite (E.nth_split _ (@Sskip VarOrder.T) _ _ func_decl_bound) func_decl_nth. reflexivity. Qed.
Definition func_drive_prefix := take 64763 lo_module_0_stmts.
Definition func_drive_suffix := drop 64764 lo_module_0_stmts.
Lemma func_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 64763 = @Sfcnct VarOrder.T (848%num) func_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma func_drive_bound : 64763 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma func_drive_split : lo_module_0_stmts = func_drive_prefix ++ (@Sfcnct VarOrder.T (848%num) func_driver_body) :: func_drive_suffix.
Proof. rewrite (E.nth_split _ (@Sskip VarOrder.T) _ _ func_drive_bound) func_drive_nth. reflexivity. Qed.
Lemma func_reg_member : (848%num) \in C.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma func_decl_before : all (E.reg_outside (848%num)) func_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma func_decl_after : all (E.reg_outside (848%num)) func_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma func_drive_after : all (register_outside (848%num)) func_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma func_initial_known : (848%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Definition fu_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (2%num)) (@Eref VarOrder.T (850%num)) (@Eref VarOrder.T (849%num))).
Definition fu_decl_prefix := take 61867 lo_module_0_stmts.
Definition fu_decl_suffix := drop 61868 lo_module_0_stmts.
Lemma fu_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 61867 = @Sreg VarOrder.T (E.inactive_self_register (851%num) 3 (60%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma fu_decl_bound : 61867 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma fu_decl_split : lo_module_0_stmts = fu_decl_prefix ++ (@Sreg VarOrder.T (E.inactive_self_register (851%num) 3 (60%num))) :: fu_decl_suffix.
Proof. rewrite (E.nth_split _ (@Sskip VarOrder.T) _ _ fu_decl_bound) fu_decl_nth. reflexivity. Qed.
Definition fu_drive_prefix := take 64762 lo_module_0_stmts.
Definition fu_drive_suffix := drop 64763 lo_module_0_stmts.
Lemma fu_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 64762 = @Sfcnct VarOrder.T (851%num) fu_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma fu_drive_bound : 64762 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma fu_drive_split : lo_module_0_stmts = fu_drive_prefix ++ (@Sfcnct VarOrder.T (851%num) fu_driver_body) :: fu_drive_suffix.
Proof. rewrite (E.nth_split _ (@Sskip VarOrder.T) _ _ fu_drive_bound) fu_drive_nth. reflexivity. Qed.
Lemma fu_reg_member : (851%num) \in C.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma fu_decl_before : all (E.reg_outside (851%num)) fu_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fu_decl_after : all (E.reg_outside (851%num)) fu_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fu_drive_after : all (register_outside (851%num)) fu_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fu_initial_known : (851%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Definition dest_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (2%num)) (@Eref VarOrder.T (835%num)) (@Eref VarOrder.T (834%num))).
Definition dest_decl_prefix := take 61872 lo_module_0_stmts.
Definition dest_decl_suffix := drop 61873 lo_module_0_stmts.
Lemma dest_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 61872 = @Sreg VarOrder.T (E.inactive_self_register (836%num) 5 (60%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma dest_decl_bound : 61872 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma dest_decl_split : lo_module_0_stmts = dest_decl_prefix ++ (@Sreg VarOrder.T (E.inactive_self_register (836%num) 5 (60%num))) :: dest_decl_suffix.
Proof. rewrite (E.nth_split _ (@Sskip VarOrder.T) _ _ dest_decl_bound) dest_decl_nth. reflexivity. Qed.
Definition dest_drive_prefix := take 64767 lo_module_0_stmts.
Definition dest_drive_suffix := drop 64768 lo_module_0_stmts.
Lemma dest_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 64767 = @Sfcnct VarOrder.T (836%num) dest_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma dest_drive_bound : 64767 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma dest_drive_split : lo_module_0_stmts = dest_drive_prefix ++ (@Sfcnct VarOrder.T (836%num) dest_driver_body) :: dest_drive_suffix.
Proof. rewrite (E.nth_split _ (@Sskip VarOrder.T) _ _ dest_drive_bound) dest_drive_nth. reflexivity. Qed.
Lemma dest_reg_member : (836%num) \in C.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma dest_decl_before : all (E.reg_outside (836%num)) dest_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dest_decl_after : all (E.reg_outside (836%num)) dest_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dest_drive_after : all (register_outside (836%num)) dest_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dest_initial_known : (836%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Definition wen_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (2%num)) (@Eref VarOrder.T (838%num)) (@Eref VarOrder.T (837%num))).
Definition wen_decl_prefix := take 61871 lo_module_0_stmts.
Definition wen_decl_suffix := drop 61872 lo_module_0_stmts.
Lemma wen_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 61871 = @Sreg VarOrder.T (E.inactive_self_register (839%num) 1 (60%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma wen_decl_bound : 61871 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma wen_decl_split : lo_module_0_stmts = wen_decl_prefix ++ (@Sreg VarOrder.T (E.inactive_self_register (839%num) 1 (60%num))) :: wen_decl_suffix.
Proof. rewrite (E.nth_split _ (@Sskip VarOrder.T) _ _ wen_decl_bound) wen_decl_nth. reflexivity. Qed.
Definition wen_drive_prefix := take 64766 lo_module_0_stmts.
Definition wen_drive_suffix := drop 64767 lo_module_0_stmts.
Lemma wen_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 64766 = @Sfcnct VarOrder.T (839%num) wen_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma wen_drive_bound : 64766 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma wen_drive_split : lo_module_0_stmts = wen_drive_prefix ++ (@Sfcnct VarOrder.T (839%num) wen_driver_body) :: wen_drive_suffix.
Proof. rewrite (E.nth_split _ (@Sskip VarOrder.T) _ _ wen_drive_bound) wen_drive_nth. reflexivity. Qed.
Lemma wen_reg_member : (839%num) \in C.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma wen_decl_before : all (E.reg_outside (839%num)) wen_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma wen_decl_after : all (E.reg_outside (839%num)) wen_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma wen_drive_after : all (register_outside (839%num)) wen_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma wen_initial_known : (839%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Definition instr_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (2%num)) (@Eref VarOrder.T (973%num)) (@Eref VarOrder.T (972%num))).
Definition instr_decl_prefix := take 61826 lo_module_0_stmts.
Definition instr_decl_suffix := drop 61827 lo_module_0_stmts.
Lemma instr_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 61826 = @Sreg VarOrder.T (E.inactive_self_register (974%num) 64 (60%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma instr_decl_bound : 61826 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma instr_decl_split : lo_module_0_stmts = instr_decl_prefix ++ (@Sreg VarOrder.T (E.inactive_self_register (974%num) 64 (60%num))) :: instr_decl_suffix.
Proof. rewrite (E.nth_split _ (@Sskip VarOrder.T) _ _ instr_decl_bound) instr_decl_nth. reflexivity. Qed.
Definition instr_drive_prefix := take 64721 lo_module_0_stmts.
Definition instr_drive_suffix := drop 64722 lo_module_0_stmts.
Lemma instr_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 64721 = @Sfcnct VarOrder.T (974%num) instr_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma instr_drive_bound : 64721 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma instr_drive_split : lo_module_0_stmts = instr_drive_prefix ++ (@Sfcnct VarOrder.T (974%num) instr_driver_body) :: instr_drive_suffix.
Proof. rewrite (E.nth_split _ (@Sskip VarOrder.T) _ _ instr_drive_bound) instr_drive_nth. reflexivity. Qed.
Lemma instr_reg_member : (974%num) \in C.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma instr_decl_before : all (E.reg_outside (974%num)) instr_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma instr_decl_after : all (E.reg_outside (974%num)) instr_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma instr_drive_after : all (register_outside (974%num)) instr_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma instr_initial_known : (974%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma func_pending_frame : all (S.outside_targets (848%num)) nut_pending.
Proof.
 apply N.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (848%num) Member (N.mem_to_list_in _ _ func_initial_known)).
Qed.
Lemma fu_pending_frame : all (S.outside_targets (851%num)) nut_pending.
Proof.
 apply N.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (851%num) Member (N.mem_to_list_in _ _ fu_initial_known)).
Qed.
Lemma dest_pending_frame : all (S.outside_targets (836%num)) nut_pending.
Proof.
 apply N.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (836%num) Member (N.mem_to_list_in _ _ dest_initial_known)).
Qed.
Lemma wen_pending_frame : all (S.outside_targets (839%num)) nut_pending.
Proof.
 apply N.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (839%num) Member (N.mem_to_list_in _ _ wen_initial_known)).
Qed.
Lemma instr_pending_frame : all (S.outside_targets (974%num)) nut_pending.
Proof.
 apply N.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (974%num) Member (N.mem_to_list_in _ _ instr_initial_known)).
Qed.
End DUTQueueSlot0Bindings.
