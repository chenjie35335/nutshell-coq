From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion.
Module DUTOperandRFBindings.




Strategy -100 [nut_pending nut_initial_known].
Definition rs1_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (8144%num)) (@Eref VarOrder.T (45959%num)) (@Eref VarOrder.T (45958%num))).
Definition rs1_decl_prefix := take 16268 lo_module_0_stmts.
Definition rs1_decl_suffix := drop 16269 lo_module_0_stmts.
Lemma rs1_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 16268 = @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (45960%num) 64 (8145%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma rs1_decl_bound : 16268 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma rs1_decl_split : lo_module_0_stmts = rs1_decl_prefix ++ (@Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (45960%num) 64 (8145%num))) :: rs1_decl_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ rs1_decl_bound) rs1_decl_nth. reflexivity. Qed.
Definition rs1_drive_prefix := take 16674 lo_module_0_stmts.
Definition rs1_drive_suffix := drop 16675 lo_module_0_stmts.
Lemma rs1_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 16674 = @Sfcnct VarOrder.T (45960%num) rs1_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma rs1_drive_bound : 16674 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma rs1_drive_split : lo_module_0_stmts = rs1_drive_prefix ++ (@Sfcnct VarOrder.T (45960%num) rs1_driver_body) :: rs1_drive_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ rs1_drive_bound) rs1_drive_nth. reflexivity. Qed.
Lemma rs1_reg_member : (45960%num) \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma rs1_decl_before : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (45960%num)) rs1_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma rs1_decl_after : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (45960%num)) rs1_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma rs1_drive_after : all (register_outside (45960%num)) rs1_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma rs1_initial_known : (45960%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Definition rs2_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (8144%num)) (@Eref VarOrder.T (45956%num)) (@Eref VarOrder.T (45955%num))).
Definition rs2_decl_prefix := take 16269 lo_module_0_stmts.
Definition rs2_decl_suffix := drop 16270 lo_module_0_stmts.
Lemma rs2_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 16269 = @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (45957%num) 64 (8145%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma rs2_decl_bound : 16269 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma rs2_decl_split : lo_module_0_stmts = rs2_decl_prefix ++ (@Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (45957%num) 64 (8145%num))) :: rs2_decl_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ rs2_decl_bound) rs2_decl_nth. reflexivity. Qed.
Definition rs2_drive_prefix := take 16675 lo_module_0_stmts.
Definition rs2_drive_suffix := drop 16676 lo_module_0_stmts.
Lemma rs2_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 16675 = @Sfcnct VarOrder.T (45957%num) rs2_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma rs2_drive_bound : 16675 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma rs2_drive_split : lo_module_0_stmts = rs2_drive_prefix ++ (@Sfcnct VarOrder.T (45957%num) rs2_driver_body) :: rs2_drive_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ rs2_drive_bound) rs2_drive_nth. reflexivity. Qed.
Lemma rs2_reg_member : (45957%num) \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma rs2_decl_before : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (45957%num)) rs2_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma rs2_decl_after : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (45957%num)) rs2_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma rs2_drive_after : all (register_outside (45957%num)) rs2_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma rs2_initial_known : (45957%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma rs1_pending_frame : all (firrtl.LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (45960%num)) nut_pending.
Proof.
 apply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (45960%num) Member (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ rs1_initial_known)).
Qed.
Lemma rs2_pending_frame : all (firrtl.LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (45957%num)) nut_pending.
Proof.
 apply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (45957%num) Member (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ rs2_initial_known)).
Qed.
End DUTOperandRFBindings.
