From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion X0ConnectionEquations.
Module ProtocolIRegs.
Definition r5929_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (5766%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (5984%num))).
Definition r5929_decl_prefix := take 57807 lo_module_0_stmts.
Definition r5929_decl_suffix := drop 57808 lo_module_0_stmts.
Lemma r5929_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 57807 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5929%num) 1 (5767%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma r5929_decl_bound : 57807 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r5929_decl_split : lo_module_0_stmts = r5929_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5929%num) 1 (5767%num)))::r5929_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r5929_decl_bound) r5929_decl_nth. reflexivity. Qed.
Definition r5929_drive_prefix := take 58728 lo_module_0_stmts.
Definition r5929_drive_suffix := drop 58729 lo_module_0_stmts.
Lemma r5929_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 58728 = @Sfcnct VarOrder.T (5929%num) r5929_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma r5929_drive_bound : 58728 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r5929_drive_split : lo_module_0_stmts = r5929_drive_prefix ++ (@Sfcnct VarOrder.T (5929%num) r5929_driver_body)::r5929_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r5929_drive_bound) r5929_drive_nth. reflexivity. Qed.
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
Lemma r5929_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (5929%num)) (LoCircuit.LoCircuit.pending lo_module_0_stmts) = true.
Proof.
 change (all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (5929%num)) nut_pending = true).
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (5929%num) Member
   (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ r5929_initial_known)).
Qed.
Definition r5976_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (5766%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (5747%num))).
Definition r5976_decl_prefix := take 57820 lo_module_0_stmts.
Definition r5976_decl_suffix := drop 57821 lo_module_0_stmts.
Lemma r5976_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 57820 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5976%num) 64 (5767%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma r5976_decl_bound : 57820 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r5976_decl_split : lo_module_0_stmts = r5976_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5976%num) 64 (5767%num)))::r5976_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r5976_decl_bound) r5976_decl_nth. reflexivity. Qed.
Definition r5976_drive_prefix := take 58733 lo_module_0_stmts.
Definition r5976_drive_suffix := drop 58734 lo_module_0_stmts.
Lemma r5976_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 58733 = @Sfcnct VarOrder.T (5976%num) r5976_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma r5976_drive_bound : 58733 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r5976_drive_split : lo_module_0_stmts = r5976_drive_prefix ++ (@Sfcnct VarOrder.T (5976%num) r5976_driver_body)::r5976_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r5976_drive_bound) r5976_drive_nth. reflexivity. Qed.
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
Lemma r5976_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (5976%num)) (LoCircuit.LoCircuit.pending lo_module_0_stmts) = true.
Proof.
 change (all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (5976%num)) nut_pending = true).
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (5976%num) Member
   (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ r5976_initial_known)).
Qed.
Definition r5978_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (5766%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (5977%num))).
Definition r5978_decl_prefix := take 57819 lo_module_0_stmts.
Definition r5978_decl_suffix := drop 57820 lo_module_0_stmts.
Lemma r5978_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 57819 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5978%num) 64 (5767%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma r5978_decl_bound : 57819 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r5978_decl_split : lo_module_0_stmts = r5978_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5978%num) 64 (5767%num)))::r5978_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r5978_decl_bound) r5978_decl_nth. reflexivity. Qed.
Definition r5978_drive_prefix := take 58732 lo_module_0_stmts.
Definition r5978_drive_suffix := drop 58733 lo_module_0_stmts.
Lemma r5978_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 58732 = @Sfcnct VarOrder.T (5978%num) r5978_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma r5978_drive_bound : 58732 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r5978_drive_split : lo_module_0_stmts = r5978_drive_prefix ++ (@Sfcnct VarOrder.T (5978%num) r5978_driver_body)::r5978_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r5978_drive_bound) r5978_drive_nth. reflexivity. Qed.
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
Lemma r5978_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (5978%num)) (LoCircuit.LoCircuit.pending lo_module_0_stmts) = true.
Proof.
 change (all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (5978%num)) nut_pending = true).
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (5978%num) Member
   (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ r5978_initial_known)).
Qed.
Definition r5979_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (5766%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (5789%num))).
Definition r5979_decl_prefix := take 57814 lo_module_0_stmts.
Definition r5979_decl_suffix := drop 57815 lo_module_0_stmts.
Lemma r5979_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 57814 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5979%num) 32 (5767%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma r5979_decl_bound : 57814 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r5979_decl_split : lo_module_0_stmts = r5979_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5979%num) 32 (5767%num)))::r5979_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r5979_decl_bound) r5979_decl_nth. reflexivity. Qed.
Definition r5979_drive_prefix := take 58731 lo_module_0_stmts.
Definition r5979_drive_suffix := drop 58732 lo_module_0_stmts.
Lemma r5979_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 58731 = @Sfcnct VarOrder.T (5979%num) r5979_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma r5979_drive_bound : 58731 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r5979_drive_split : lo_module_0_stmts = r5979_drive_prefix ++ (@Sfcnct VarOrder.T (5979%num) r5979_driver_body)::r5979_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r5979_drive_bound) r5979_drive_nth. reflexivity. Qed.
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
Lemma r5979_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (5979%num)) (LoCircuit.LoCircuit.pending lo_module_0_stmts) = true.
Proof.
 change (all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (5979%num)) nut_pending = true).
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (5979%num) Member
   (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ r5979_initial_known)).
Qed.
Definition r5981_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (5766%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (5980%num))).
Definition r5981_decl_prefix := take 57813 lo_module_0_stmts.
Definition r5981_decl_suffix := drop 57814 lo_module_0_stmts.
Lemma r5981_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 57813 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5981%num) 64 (5767%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma r5981_decl_bound : 57813 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r5981_decl_split : lo_module_0_stmts = r5981_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5981%num) 64 (5767%num)))::r5981_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r5981_decl_bound) r5981_decl_nth. reflexivity. Qed.
Definition r5981_drive_prefix := take 58730 lo_module_0_stmts.
Definition r5981_drive_suffix := drop 58731 lo_module_0_stmts.
Lemma r5981_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 58730 = @Sfcnct VarOrder.T (5981%num) r5981_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma r5981_drive_bound : 58730 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r5981_drive_split : lo_module_0_stmts = r5981_drive_prefix ++ (@Sfcnct VarOrder.T (5981%num) r5981_driver_body)::r5981_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r5981_drive_bound) r5981_drive_nth. reflexivity. Qed.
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
Lemma r5981_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (5981%num)) (LoCircuit.LoCircuit.pending lo_module_0_stmts) = true.
Proof.
 change (all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (5981%num)) nut_pending = true).
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (5981%num) Member
   (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ r5981_initial_known)).
Qed.
Definition r5983_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (5766%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (5982%num))).
Definition r5983_decl_prefix := take 57808 lo_module_0_stmts.
Definition r5983_decl_suffix := drop 57809 lo_module_0_stmts.
Lemma r5983_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 57808 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5983%num) 1 (5767%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma r5983_decl_bound : 57808 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r5983_decl_split : lo_module_0_stmts = r5983_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5983%num) 1 (5767%num)))::r5983_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r5983_decl_bound) r5983_decl_nth. reflexivity. Qed.
Definition r5983_drive_prefix := take 58729 lo_module_0_stmts.
Definition r5983_drive_suffix := drop 58730 lo_module_0_stmts.
Lemma r5983_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 58729 = @Sfcnct VarOrder.T (5983%num) r5983_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma r5983_drive_bound : 58729 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma r5983_drive_split : lo_module_0_stmts = r5983_drive_prefix ++ (@Sfcnct VarOrder.T (5983%num) r5983_driver_body)::r5983_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ r5983_drive_bound) r5983_drive_nth. reflexivity. Qed.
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
Lemma r5983_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (5983%num)) (LoCircuit.LoCircuit.pending lo_module_0_stmts) = true.
Proof.
 change (all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (5983%num)) nut_pending = true).
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (5983%num) Member
   (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ r5983_initial_known)).
Qed.
End ProtocolIRegs.
