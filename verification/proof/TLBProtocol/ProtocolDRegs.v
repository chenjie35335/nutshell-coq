From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion X0ConnectionEquations.
Module ProtocolDRegs.
Definition r4227_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (3623%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (4282%num))).
Definition r4227_decl_prefix := take 59911 lo_module_0_stmts.
Definition r4227_decl_suffix := drop 59912 lo_module_0_stmts.
Lemma r4227_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 59911 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (4227%num) 1 (3624%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma r4227_decl_bound : 59911 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r4227_decl_split : lo_module_0_stmts = r4227_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (4227%num) 1 (3624%num)))::r4227_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r4227_decl_bound) r4227_decl_nth. reflexivity. Qed.
Definition r4227_drive_prefix := take 60766 lo_module_0_stmts.
Definition r4227_drive_suffix := drop 60767 lo_module_0_stmts.
Lemma r4227_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 60766 = @Sfcnct VarOrder.T (4227%num) r4227_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma r4227_drive_bound : 60766 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r4227_drive_split : lo_module_0_stmts = r4227_drive_prefix ++ (@Sfcnct VarOrder.T (4227%num) r4227_driver_body)::r4227_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r4227_drive_bound) r4227_drive_nth. reflexivity. Qed.
Lemma r4227_is_reg : (4227%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r4227_initial_known : (4227%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma r4227_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (4227%num)) r4227_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r4227_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (4227%num)) r4227_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r4227_drive_after : all (register_outside (4227%num)) r4227_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r4227_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (4227%num)) (LoCircuit.LoCircuit.pending lo_module_0_stmts) = true.
Proof.
 change (all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (4227%num)) nut_pending = true).
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (4227%num) Member
   (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ r4227_initial_known)).
Qed.
Definition r4274_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (3623%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (3605%num))).
Definition r4274_decl_prefix := take 59924 lo_module_0_stmts.
Definition r4274_decl_suffix := drop 59925 lo_module_0_stmts.
Lemma r4274_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 59924 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (4274%num) 64 (3624%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma r4274_decl_bound : 59924 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r4274_decl_split : lo_module_0_stmts = r4274_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (4274%num) 64 (3624%num)))::r4274_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r4274_decl_bound) r4274_decl_nth. reflexivity. Qed.
Definition r4274_drive_prefix := take 60771 lo_module_0_stmts.
Definition r4274_drive_suffix := drop 60772 lo_module_0_stmts.
Lemma r4274_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 60771 = @Sfcnct VarOrder.T (4274%num) r4274_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma r4274_drive_bound : 60771 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r4274_drive_split : lo_module_0_stmts = r4274_drive_prefix ++ (@Sfcnct VarOrder.T (4274%num) r4274_driver_body)::r4274_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r4274_drive_bound) r4274_drive_nth. reflexivity. Qed.
Lemma r4274_is_reg : (4274%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r4274_initial_known : (4274%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma r4274_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (4274%num)) r4274_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r4274_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (4274%num)) r4274_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r4274_drive_after : all (register_outside (4274%num)) r4274_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r4274_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (4274%num)) (LoCircuit.LoCircuit.pending lo_module_0_stmts) = true.
Proof.
 change (all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (4274%num)) nut_pending = true).
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (4274%num) Member
   (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ r4274_initial_known)).
Qed.
Definition r4276_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (3623%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (4275%num))).
Definition r4276_decl_prefix := take 59923 lo_module_0_stmts.
Definition r4276_decl_suffix := drop 59924 lo_module_0_stmts.
Lemma r4276_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 59923 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (4276%num) 64 (3624%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma r4276_decl_bound : 59923 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r4276_decl_split : lo_module_0_stmts = r4276_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (4276%num) 64 (3624%num)))::r4276_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r4276_decl_bound) r4276_decl_nth. reflexivity. Qed.
Definition r4276_drive_prefix := take 60770 lo_module_0_stmts.
Definition r4276_drive_suffix := drop 60771 lo_module_0_stmts.
Lemma r4276_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 60770 = @Sfcnct VarOrder.T (4276%num) r4276_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma r4276_drive_bound : 60770 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r4276_drive_split : lo_module_0_stmts = r4276_drive_prefix ++ (@Sfcnct VarOrder.T (4276%num) r4276_driver_body)::r4276_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r4276_drive_bound) r4276_drive_nth. reflexivity. Qed.
Lemma r4276_is_reg : (4276%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r4276_initial_known : (4276%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma r4276_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (4276%num)) r4276_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r4276_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (4276%num)) r4276_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r4276_drive_after : all (register_outside (4276%num)) r4276_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r4276_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (4276%num)) (LoCircuit.LoCircuit.pending lo_module_0_stmts) = true.
Proof.
 change (all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (4276%num)) nut_pending = true).
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (4276%num) Member
   (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ r4276_initial_known)).
Qed.
Definition r4277_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (3623%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (3649%num))).
Definition r4277_decl_prefix := take 59918 lo_module_0_stmts.
Definition r4277_decl_suffix := drop 59919 lo_module_0_stmts.
Lemma r4277_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 59918 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (4277%num) 32 (3624%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma r4277_decl_bound : 59918 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r4277_decl_split : lo_module_0_stmts = r4277_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (4277%num) 32 (3624%num)))::r4277_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r4277_decl_bound) r4277_decl_nth. reflexivity. Qed.
Definition r4277_drive_prefix := take 60769 lo_module_0_stmts.
Definition r4277_drive_suffix := drop 60770 lo_module_0_stmts.
Lemma r4277_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 60769 = @Sfcnct VarOrder.T (4277%num) r4277_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma r4277_drive_bound : 60769 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r4277_drive_split : lo_module_0_stmts = r4277_drive_prefix ++ (@Sfcnct VarOrder.T (4277%num) r4277_driver_body)::r4277_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r4277_drive_bound) r4277_drive_nth. reflexivity. Qed.
Lemma r4277_is_reg : (4277%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r4277_initial_known : (4277%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma r4277_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (4277%num)) r4277_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r4277_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (4277%num)) r4277_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r4277_drive_after : all (register_outside (4277%num)) r4277_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r4277_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (4277%num)) (LoCircuit.LoCircuit.pending lo_module_0_stmts) = true.
Proof.
 change (all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (4277%num)) nut_pending = true).
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (4277%num) Member
   (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ r4277_initial_known)).
Qed.
Definition r4279_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (3623%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (4278%num))).
Definition r4279_decl_prefix := take 59917 lo_module_0_stmts.
Definition r4279_decl_suffix := drop 59918 lo_module_0_stmts.
Lemma r4279_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 59917 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (4279%num) 64 (3624%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma r4279_decl_bound : 59917 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r4279_decl_split : lo_module_0_stmts = r4279_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (4279%num) 64 (3624%num)))::r4279_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r4279_decl_bound) r4279_decl_nth. reflexivity. Qed.
Definition r4279_drive_prefix := take 60768 lo_module_0_stmts.
Definition r4279_drive_suffix := drop 60769 lo_module_0_stmts.
Lemma r4279_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 60768 = @Sfcnct VarOrder.T (4279%num) r4279_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma r4279_drive_bound : 60768 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r4279_drive_split : lo_module_0_stmts = r4279_drive_prefix ++ (@Sfcnct VarOrder.T (4279%num) r4279_driver_body)::r4279_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r4279_drive_bound) r4279_drive_nth. reflexivity. Qed.
Lemma r4279_is_reg : (4279%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r4279_initial_known : (4279%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma r4279_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (4279%num)) r4279_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r4279_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (4279%num)) r4279_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r4279_drive_after : all (register_outside (4279%num)) r4279_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r4279_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (4279%num)) (LoCircuit.LoCircuit.pending lo_module_0_stmts) = true.
Proof.
 change (all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (4279%num)) nut_pending = true).
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (4279%num) Member
   (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ r4279_initial_known)).
Qed.
Definition r4281_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (3623%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (4280%num))).
Definition r4281_decl_prefix := take 59912 lo_module_0_stmts.
Definition r4281_decl_suffix := drop 59913 lo_module_0_stmts.
Lemma r4281_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 59912 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (4281%num) 1 (3624%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma r4281_decl_bound : 59912 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r4281_decl_split : lo_module_0_stmts = r4281_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (4281%num) 1 (3624%num)))::r4281_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r4281_decl_bound) r4281_decl_nth. reflexivity. Qed.
Definition r4281_drive_prefix := take 60767 lo_module_0_stmts.
Definition r4281_drive_suffix := drop 60768 lo_module_0_stmts.
Lemma r4281_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 60767 = @Sfcnct VarOrder.T (4281%num) r4281_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma r4281_drive_bound : 60767 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r4281_drive_split : lo_module_0_stmts = r4281_drive_prefix ++ (@Sfcnct VarOrder.T (4281%num) r4281_driver_body)::r4281_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r4281_drive_bound) r4281_drive_nth. reflexivity. Qed.
Lemma r4281_is_reg : (4281%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r4281_initial_known : (4281%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma r4281_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (4281%num)) r4281_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r4281_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (4281%num)) r4281_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r4281_drive_after : all (register_outside (4281%num)) r4281_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r4281_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (4281%num)) (LoCircuit.LoCircuit.pending lo_module_0_stmts) = true.
Proof.
 change (all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (4281%num)) nut_pending = true).
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (4281%num) Member
   (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ r4281_initial_known)).
Qed.
End ProtocolDRegs.
