From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion.
Module DUTQueueOperandBindings.
Module C := LoCircuit.LoCircuit.
Module E := LoRFRegisterFacts.LoRFRegisterFacts.
Module N := LoFormalNodeEquations.LoFormalNodeEquations.
Module S := LoFormalExecutionFacts.LoFormalExecutionFacts.
Strategy -100 [nut_pending nut_initial_known].
Definition src1_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (2%num)) (@Eref VarOrder.T (856%num)) (@Eref VarOrder.T (855%num))).
Definition src1_decl_prefix := take 61865 lo_module_0_stmts.
Definition src1_decl_suffix := drop 61866 lo_module_0_stmts.
Lemma src1_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 61865 = @Sreg VarOrder.T (E.inactive_self_register (857%num) 1 (60%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma src1_decl_bound : 61865 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma src1_decl_split : lo_module_0_stmts = src1_decl_prefix ++ (@Sreg VarOrder.T (E.inactive_self_register (857%num) 1 (60%num))) :: src1_decl_suffix.
Proof. rewrite (E.nth_split _ (@Sskip VarOrder.T) _ _ src1_decl_bound) src1_decl_nth. reflexivity. Qed.
Definition src1_drive_prefix := take 64760 lo_module_0_stmts.
Definition src1_drive_suffix := drop 64761 lo_module_0_stmts.
Lemma src1_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 64760 = @Sfcnct VarOrder.T (857%num) src1_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma src1_drive_bound : 64760 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma src1_drive_split : lo_module_0_stmts = src1_drive_prefix ++ (@Sfcnct VarOrder.T (857%num) src1_driver_body) :: src1_drive_suffix.
Proof. rewrite (E.nth_split _ (@Sskip VarOrder.T) _ _ src1_drive_bound) src1_drive_nth. reflexivity. Qed.
Lemma src1_reg_member : (857%num) \in C.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma src1_decl_before : all (E.reg_outside (857%num)) src1_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma src1_decl_after : all (E.reg_outside (857%num)) src1_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma src1_drive_after : all (register_outside (857%num)) src1_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma src1_initial_known : (857%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Definition src2_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (2%num)) (@Eref VarOrder.T (853%num)) (@Eref VarOrder.T (852%num))).
Definition src2_decl_prefix := take 61866 lo_module_0_stmts.
Definition src2_decl_suffix := drop 61867 lo_module_0_stmts.
Lemma src2_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 61866 = @Sreg VarOrder.T (E.inactive_self_register (854%num) 1 (60%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma src2_decl_bound : 61866 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma src2_decl_split : lo_module_0_stmts = src2_decl_prefix ++ (@Sreg VarOrder.T (E.inactive_self_register (854%num) 1 (60%num))) :: src2_decl_suffix.
Proof. rewrite (E.nth_split _ (@Sskip VarOrder.T) _ _ src2_decl_bound) src2_decl_nth. reflexivity. Qed.
Definition src2_drive_prefix := take 64761 lo_module_0_stmts.
Definition src2_drive_suffix := drop 64762 lo_module_0_stmts.
Lemma src2_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 64761 = @Sfcnct VarOrder.T (854%num) src2_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma src2_drive_bound : 64761 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma src2_drive_split : lo_module_0_stmts = src2_drive_prefix ++ (@Sfcnct VarOrder.T (854%num) src2_driver_body) :: src2_drive_suffix.
Proof. rewrite (E.nth_split _ (@Sskip VarOrder.T) _ _ src2_drive_bound) src2_drive_nth. reflexivity. Qed.
Lemma src2_reg_member : (854%num) \in C.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma src2_decl_before : all (E.reg_outside (854%num)) src2_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma src2_decl_after : all (E.reg_outside (854%num)) src2_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma src2_drive_after : all (register_outside (854%num)) src2_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma src2_initial_known : (854%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Definition rs1_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (2%num)) (@Eref VarOrder.T (844%num)) (@Eref VarOrder.T (843%num))).
Definition rs1_decl_prefix := take 61869 lo_module_0_stmts.
Definition rs1_decl_suffix := drop 61870 lo_module_0_stmts.
Lemma rs1_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 61869 = @Sreg VarOrder.T (E.inactive_self_register (845%num) 5 (60%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma rs1_decl_bound : 61869 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma rs1_decl_split : lo_module_0_stmts = rs1_decl_prefix ++ (@Sreg VarOrder.T (E.inactive_self_register (845%num) 5 (60%num))) :: rs1_decl_suffix.
Proof. rewrite (E.nth_split _ (@Sskip VarOrder.T) _ _ rs1_decl_bound) rs1_decl_nth. reflexivity. Qed.
Definition rs1_drive_prefix := take 64764 lo_module_0_stmts.
Definition rs1_drive_suffix := drop 64765 lo_module_0_stmts.
Lemma rs1_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 64764 = @Sfcnct VarOrder.T (845%num) rs1_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma rs1_drive_bound : 64764 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma rs1_drive_split : lo_module_0_stmts = rs1_drive_prefix ++ (@Sfcnct VarOrder.T (845%num) rs1_driver_body) :: rs1_drive_suffix.
Proof. rewrite (E.nth_split _ (@Sskip VarOrder.T) _ _ rs1_drive_bound) rs1_drive_nth. reflexivity. Qed.
Lemma rs1_reg_member : (845%num) \in C.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma rs1_decl_before : all (E.reg_outside (845%num)) rs1_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma rs1_decl_after : all (E.reg_outside (845%num)) rs1_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma rs1_drive_after : all (register_outside (845%num)) rs1_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma rs1_initial_known : (845%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Definition rs2_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (2%num)) (@Eref VarOrder.T (841%num)) (@Eref VarOrder.T (840%num))).
Definition rs2_decl_prefix := take 61870 lo_module_0_stmts.
Definition rs2_decl_suffix := drop 61871 lo_module_0_stmts.
Lemma rs2_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 61870 = @Sreg VarOrder.T (E.inactive_self_register (842%num) 5 (60%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma rs2_decl_bound : 61870 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma rs2_decl_split : lo_module_0_stmts = rs2_decl_prefix ++ (@Sreg VarOrder.T (E.inactive_self_register (842%num) 5 (60%num))) :: rs2_decl_suffix.
Proof. rewrite (E.nth_split _ (@Sskip VarOrder.T) _ _ rs2_decl_bound) rs2_decl_nth. reflexivity. Qed.
Definition rs2_drive_prefix := take 64765 lo_module_0_stmts.
Definition rs2_drive_suffix := drop 64766 lo_module_0_stmts.
Lemma rs2_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 64765 = @Sfcnct VarOrder.T (842%num) rs2_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma rs2_drive_bound : 64765 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma rs2_drive_split : lo_module_0_stmts = rs2_drive_prefix ++ (@Sfcnct VarOrder.T (842%num) rs2_driver_body) :: rs2_drive_suffix.
Proof. rewrite (E.nth_split _ (@Sskip VarOrder.T) _ _ rs2_drive_bound) rs2_drive_nth. reflexivity. Qed.
Lemma rs2_reg_member : (842%num) \in C.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma rs2_decl_before : all (E.reg_outside (842%num)) rs2_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma rs2_decl_after : all (E.reg_outside (842%num)) rs2_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma rs2_drive_after : all (register_outside (842%num)) rs2_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma rs2_initial_known : (842%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma src1_pending_frame : all (S.outside_targets (857%num)) nut_pending.
Proof.
 apply N.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (857%num) Member (N.mem_to_list_in _ _ src1_initial_known)).
Qed.
Lemma src2_pending_frame : all (S.outside_targets (854%num)) nut_pending.
Proof.
 apply N.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (854%num) Member (N.mem_to_list_in _ _ src2_initial_known)).
Qed.
Lemma rs1_pending_frame : all (S.outside_targets (845%num)) nut_pending.
Proof.
 apply N.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (845%num) Member (N.mem_to_list_in _ _ rs1_initial_known)).
Qed.
Lemma rs2_pending_frame : all (S.outside_targets (842%num)) nut_pending.
Proof.
 apply N.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (842%num) Member (N.mem_to_list_in _ _ rs2_initial_known)).
Qed.
End DUTQueueOperandBindings.
