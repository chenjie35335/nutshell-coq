From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic ResetExecution.
Module ProtocolDRegs.
Definition r4227_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (3623%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (4282%num))).
Notation r4227_decl_prefix := (take 97686 lo_module_0_stmts).
Notation r4227_decl_suffix := (drop 97686.+1 lo_module_0_stmts).
Lemma r4227_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 97686 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (4227%num) 1 (3624%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma r4227_decl_bound : 97686 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r4227_decl_split : lo_module_0_stmts = r4227_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (4227%num) 1 (3624%num)))::r4227_decl_suffix.
Proof. rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r4227_decl_bound) r4227_decl_nth. reflexivity. Qed.
Notation r4227_drive_prefix := (take 98541 lo_module_0_stmts).
Notation r4227_drive_suffix := (drop 98541.+1 lo_module_0_stmts).
Lemma r4227_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 98541 = @Sfcnct VarOrder.T (4227%num) r4227_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma r4227_drive_bound : 98541 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r4227_drive_split : lo_module_0_stmts = r4227_drive_prefix ++ (@Sfcnct VarOrder.T (4227%num) r4227_driver_body)::r4227_drive_suffix.
Proof. rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r4227_drive_bound) r4227_drive_nth. reflexivity. Qed.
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
Lemma r4227_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (4227%num)) nut_pending = true.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (4227%num) Member
   (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ r4227_initial_known)).
Qed.
Definition r4274_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (3623%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (3605%num))).
Notation r4274_decl_prefix := (take 97699 lo_module_0_stmts).
Notation r4274_decl_suffix := (drop 97699.+1 lo_module_0_stmts).
Lemma r4274_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 97699 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (4274%num) 64 (3624%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma r4274_decl_bound : 97699 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r4274_decl_split : lo_module_0_stmts = r4274_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (4274%num) 64 (3624%num)))::r4274_decl_suffix.
Proof. rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r4274_decl_bound) r4274_decl_nth. reflexivity. Qed.
Notation r4274_drive_prefix := (take 98546 lo_module_0_stmts).
Notation r4274_drive_suffix := (drop 98546.+1 lo_module_0_stmts).
Lemma r4274_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 98546 = @Sfcnct VarOrder.T (4274%num) r4274_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma r4274_drive_bound : 98546 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r4274_drive_split : lo_module_0_stmts = r4274_drive_prefix ++ (@Sfcnct VarOrder.T (4274%num) r4274_driver_body)::r4274_drive_suffix.
Proof. rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r4274_drive_bound) r4274_drive_nth. reflexivity. Qed.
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
Lemma r4274_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (4274%num)) nut_pending = true.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (4274%num) Member
   (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ r4274_initial_known)).
Qed.
Definition r4276_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (3623%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (4275%num))).
Notation r4276_decl_prefix := (take 97698 lo_module_0_stmts).
Notation r4276_decl_suffix := (drop 97698.+1 lo_module_0_stmts).
Lemma r4276_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 97698 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (4276%num) 64 (3624%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma r4276_decl_bound : 97698 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r4276_decl_split : lo_module_0_stmts = r4276_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (4276%num) 64 (3624%num)))::r4276_decl_suffix.
Proof. rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r4276_decl_bound) r4276_decl_nth. reflexivity. Qed.
Notation r4276_drive_prefix := (take 98545 lo_module_0_stmts).
Notation r4276_drive_suffix := (drop 98545.+1 lo_module_0_stmts).
Lemma r4276_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 98545 = @Sfcnct VarOrder.T (4276%num) r4276_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma r4276_drive_bound : 98545 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r4276_drive_split : lo_module_0_stmts = r4276_drive_prefix ++ (@Sfcnct VarOrder.T (4276%num) r4276_driver_body)::r4276_drive_suffix.
Proof. rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r4276_drive_bound) r4276_drive_nth. reflexivity. Qed.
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
Lemma r4276_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (4276%num)) nut_pending = true.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (4276%num) Member
   (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ r4276_initial_known)).
Qed.
Definition r4277_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (3623%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (3649%num))).
Notation r4277_decl_prefix := (take 97693 lo_module_0_stmts).
Notation r4277_decl_suffix := (drop 97693.+1 lo_module_0_stmts).
Lemma r4277_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 97693 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (4277%num) 32 (3624%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma r4277_decl_bound : 97693 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r4277_decl_split : lo_module_0_stmts = r4277_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (4277%num) 32 (3624%num)))::r4277_decl_suffix.
Proof. rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r4277_decl_bound) r4277_decl_nth. reflexivity. Qed.
Notation r4277_drive_prefix := (take 98544 lo_module_0_stmts).
Notation r4277_drive_suffix := (drop 98544.+1 lo_module_0_stmts).
Lemma r4277_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 98544 = @Sfcnct VarOrder.T (4277%num) r4277_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma r4277_drive_bound : 98544 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r4277_drive_split : lo_module_0_stmts = r4277_drive_prefix ++ (@Sfcnct VarOrder.T (4277%num) r4277_driver_body)::r4277_drive_suffix.
Proof. rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r4277_drive_bound) r4277_drive_nth. reflexivity. Qed.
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
Lemma r4277_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (4277%num)) nut_pending = true.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (4277%num) Member
   (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ r4277_initial_known)).
Qed.
Definition r4279_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (3623%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (4278%num))).
Notation r4279_decl_prefix := (take 97692 lo_module_0_stmts).
Notation r4279_decl_suffix := (drop 97692.+1 lo_module_0_stmts).
Lemma r4279_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 97692 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (4279%num) 64 (3624%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma r4279_decl_bound : 97692 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r4279_decl_split : lo_module_0_stmts = r4279_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (4279%num) 64 (3624%num)))::r4279_decl_suffix.
Proof. rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r4279_decl_bound) r4279_decl_nth. reflexivity. Qed.
Notation r4279_drive_prefix := (take 98543 lo_module_0_stmts).
Notation r4279_drive_suffix := (drop 98543.+1 lo_module_0_stmts).
Lemma r4279_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 98543 = @Sfcnct VarOrder.T (4279%num) r4279_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma r4279_drive_bound : 98543 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r4279_drive_split : lo_module_0_stmts = r4279_drive_prefix ++ (@Sfcnct VarOrder.T (4279%num) r4279_driver_body)::r4279_drive_suffix.
Proof. rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r4279_drive_bound) r4279_drive_nth. reflexivity. Qed.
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
Lemma r4279_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (4279%num)) nut_pending = true.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (4279%num) Member
   (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ r4279_initial_known)).
Qed.
Definition r4281_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (3623%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (4280%num))).
Notation r4281_decl_prefix := (take 97687 lo_module_0_stmts).
Notation r4281_decl_suffix := (drop 97687.+1 lo_module_0_stmts).
Lemma r4281_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 97687 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (4281%num) 1 (3624%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma r4281_decl_bound : 97687 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r4281_decl_split : lo_module_0_stmts = r4281_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (4281%num) 1 (3624%num)))::r4281_decl_suffix.
Proof. rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r4281_decl_bound) r4281_decl_nth. reflexivity. Qed.
Notation r4281_drive_prefix := (take 98542 lo_module_0_stmts).
Notation r4281_drive_suffix := (drop 98542.+1 lo_module_0_stmts).
Lemma r4281_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 98542 = @Sfcnct VarOrder.T (4281%num) r4281_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma r4281_drive_bound : 98542 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r4281_drive_split : lo_module_0_stmts = r4281_drive_prefix ++ (@Sfcnct VarOrder.T (4281%num) r4281_driver_body)::r4281_drive_suffix.
Proof. rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r4281_drive_bound) r4281_drive_nth. reflexivity. Qed.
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
Lemma r4281_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (4281%num)) nut_pending = true.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (4281%num) Member
   (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ r4281_initial_known)).
Qed.
End ProtocolDRegs.

Module ProtocolIRegs.
Definition r5929_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (5766%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (5984%num))).
Notation r5929_decl_prefix := (take 95582 lo_module_0_stmts).
Notation r5929_decl_suffix := (drop 95582.+1 lo_module_0_stmts).
Lemma r5929_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 95582 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5929%num) 1 (5767%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma r5929_decl_bound : 95582 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r5929_decl_split : lo_module_0_stmts = r5929_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5929%num) 1 (5767%num)))::r5929_decl_suffix.
Proof. rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r5929_decl_bound) r5929_decl_nth. reflexivity. Qed.
Notation r5929_drive_prefix := (take 96503 lo_module_0_stmts).
Notation r5929_drive_suffix := (drop 96503.+1 lo_module_0_stmts).
Lemma r5929_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 96503 = @Sfcnct VarOrder.T (5929%num) r5929_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma r5929_drive_bound : 96503 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r5929_drive_split : lo_module_0_stmts = r5929_drive_prefix ++ (@Sfcnct VarOrder.T (5929%num) r5929_driver_body)::r5929_drive_suffix.
Proof. rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r5929_drive_bound) r5929_drive_nth. reflexivity. Qed.
Lemma r5929_is_reg : (5929%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r5929_initial_known : (5929%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma r5929_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (5929%num)) r5929_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r5929_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (5929%num)) r5929_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r5929_drive_after : all (register_outside (5929%num)) r5929_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r5929_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (5929%num)) nut_pending = true.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (5929%num) Member
   (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ r5929_initial_known)).
Qed.
Definition r5976_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (5766%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (5747%num))).
Notation r5976_decl_prefix := (take 95595 lo_module_0_stmts).
Notation r5976_decl_suffix := (drop 95595.+1 lo_module_0_stmts).
Lemma r5976_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 95595 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5976%num) 64 (5767%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma r5976_decl_bound : 95595 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r5976_decl_split : lo_module_0_stmts = r5976_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5976%num) 64 (5767%num)))::r5976_decl_suffix.
Proof. rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r5976_decl_bound) r5976_decl_nth. reflexivity. Qed.
Notation r5976_drive_prefix := (take 96508 lo_module_0_stmts).
Notation r5976_drive_suffix := (drop 96508.+1 lo_module_0_stmts).
Lemma r5976_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 96508 = @Sfcnct VarOrder.T (5976%num) r5976_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma r5976_drive_bound : 96508 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r5976_drive_split : lo_module_0_stmts = r5976_drive_prefix ++ (@Sfcnct VarOrder.T (5976%num) r5976_driver_body)::r5976_drive_suffix.
Proof. rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r5976_drive_bound) r5976_drive_nth. reflexivity. Qed.
Lemma r5976_is_reg : (5976%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r5976_initial_known : (5976%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma r5976_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (5976%num)) r5976_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r5976_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (5976%num)) r5976_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r5976_drive_after : all (register_outside (5976%num)) r5976_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r5976_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (5976%num)) nut_pending = true.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (5976%num) Member
   (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ r5976_initial_known)).
Qed.
Definition r5978_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (5766%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (5977%num))).
Notation r5978_decl_prefix := (take 95594 lo_module_0_stmts).
Notation r5978_decl_suffix := (drop 95594.+1 lo_module_0_stmts).
Lemma r5978_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 95594 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5978%num) 64 (5767%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma r5978_decl_bound : 95594 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r5978_decl_split : lo_module_0_stmts = r5978_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5978%num) 64 (5767%num)))::r5978_decl_suffix.
Proof. rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r5978_decl_bound) r5978_decl_nth. reflexivity. Qed.
Notation r5978_drive_prefix := (take 96507 lo_module_0_stmts).
Notation r5978_drive_suffix := (drop 96507.+1 lo_module_0_stmts).
Lemma r5978_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 96507 = @Sfcnct VarOrder.T (5978%num) r5978_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma r5978_drive_bound : 96507 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r5978_drive_split : lo_module_0_stmts = r5978_drive_prefix ++ (@Sfcnct VarOrder.T (5978%num) r5978_driver_body)::r5978_drive_suffix.
Proof. rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r5978_drive_bound) r5978_drive_nth. reflexivity. Qed.
Lemma r5978_is_reg : (5978%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r5978_initial_known : (5978%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma r5978_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (5978%num)) r5978_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r5978_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (5978%num)) r5978_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r5978_drive_after : all (register_outside (5978%num)) r5978_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r5978_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (5978%num)) nut_pending = true.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (5978%num) Member
   (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ r5978_initial_known)).
Qed.
Definition r5979_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (5766%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (5789%num))).
Notation r5979_decl_prefix := (take 95589 lo_module_0_stmts).
Notation r5979_decl_suffix := (drop 95589.+1 lo_module_0_stmts).
Lemma r5979_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 95589 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5979%num) 32 (5767%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma r5979_decl_bound : 95589 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r5979_decl_split : lo_module_0_stmts = r5979_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5979%num) 32 (5767%num)))::r5979_decl_suffix.
Proof. rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r5979_decl_bound) r5979_decl_nth. reflexivity. Qed.
Notation r5979_drive_prefix := (take 96506 lo_module_0_stmts).
Notation r5979_drive_suffix := (drop 96506.+1 lo_module_0_stmts).
Lemma r5979_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 96506 = @Sfcnct VarOrder.T (5979%num) r5979_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma r5979_drive_bound : 96506 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r5979_drive_split : lo_module_0_stmts = r5979_drive_prefix ++ (@Sfcnct VarOrder.T (5979%num) r5979_driver_body)::r5979_drive_suffix.
Proof. rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r5979_drive_bound) r5979_drive_nth. reflexivity. Qed.
Lemma r5979_is_reg : (5979%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r5979_initial_known : (5979%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma r5979_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (5979%num)) r5979_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r5979_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (5979%num)) r5979_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r5979_drive_after : all (register_outside (5979%num)) r5979_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r5979_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (5979%num)) nut_pending = true.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (5979%num) Member
   (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ r5979_initial_known)).
Qed.
Definition r5981_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (5766%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (5980%num))).
Notation r5981_decl_prefix := (take 95588 lo_module_0_stmts).
Notation r5981_decl_suffix := (drop 95588.+1 lo_module_0_stmts).
Lemma r5981_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 95588 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5981%num) 64 (5767%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma r5981_decl_bound : 95588 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r5981_decl_split : lo_module_0_stmts = r5981_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5981%num) 64 (5767%num)))::r5981_decl_suffix.
Proof. rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r5981_decl_bound) r5981_decl_nth. reflexivity. Qed.
Notation r5981_drive_prefix := (take 96505 lo_module_0_stmts).
Notation r5981_drive_suffix := (drop 96505.+1 lo_module_0_stmts).
Lemma r5981_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 96505 = @Sfcnct VarOrder.T (5981%num) r5981_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma r5981_drive_bound : 96505 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r5981_drive_split : lo_module_0_stmts = r5981_drive_prefix ++ (@Sfcnct VarOrder.T (5981%num) r5981_driver_body)::r5981_drive_suffix.
Proof. rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r5981_drive_bound) r5981_drive_nth. reflexivity. Qed.
Lemma r5981_is_reg : (5981%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r5981_initial_known : (5981%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma r5981_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (5981%num)) r5981_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r5981_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (5981%num)) r5981_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r5981_drive_after : all (register_outside (5981%num)) r5981_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r5981_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (5981%num)) nut_pending = true.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (5981%num) Member
   (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ r5981_initial_known)).
Qed.
Definition r5983_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (5766%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (5982%num))).
Notation r5983_decl_prefix := (take 95583 lo_module_0_stmts).
Notation r5983_decl_suffix := (drop 95583.+1 lo_module_0_stmts).
Lemma r5983_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 95583 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5983%num) 1 (5767%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma r5983_decl_bound : 95583 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r5983_decl_split : lo_module_0_stmts = r5983_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5983%num) 1 (5767%num)))::r5983_decl_suffix.
Proof. rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r5983_decl_bound) r5983_decl_nth. reflexivity. Qed.
Notation r5983_drive_prefix := (take 96504 lo_module_0_stmts).
Notation r5983_drive_suffix := (drop 96504.+1 lo_module_0_stmts).
Lemma r5983_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 96504 = @Sfcnct VarOrder.T (5983%num) r5983_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma r5983_drive_bound : 96504 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r5983_drive_split : lo_module_0_stmts = r5983_drive_prefix ++ (@Sfcnct VarOrder.T (5983%num) r5983_driver_body)::r5983_drive_suffix.
Proof. rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r5983_drive_bound) r5983_drive_nth. reflexivity. Qed.
Lemma r5983_is_reg : (5983%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r5983_initial_known : (5983%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma r5983_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (5983%num)) r5983_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r5983_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (5983%num)) r5983_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r5983_drive_after : all (register_outside (5983%num)) r5983_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma r5983_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (5983%num)) nut_pending = true.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (5983%num) Member
   (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ r5983_initial_known)).
Qed.
End ProtocolIRegs.
