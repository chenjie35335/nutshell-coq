From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRFRegisterFacts TLBRegisterProjection.
From NutFixed Require Import UpdatedStatic.
Module DUTFrontendPipelineBindings.
Strategy -100 [nut_pending nut_initial_known].
Definition valid_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (1343%num)) (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T (81528%num))).
Definition valid_decl_prefix := take 14860 lo_module_0_stmts.
Definition valid_decl_suffix := drop 14861 lo_module_0_stmts.
Lemma valid_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 14860 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (81529%num) 1 (1344%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma valid_decl_bound : 14860 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma valid_decl_split : lo_module_0_stmts = valid_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (81529%num) 1 (1344%num))) :: valid_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ valid_decl_bound) valid_decl_nth. reflexivity. Qed.
Definition valid_drive_prefix := take 16021 lo_module_0_stmts.
Definition valid_drive_suffix := drop 16022 lo_module_0_stmts.
Lemma valid_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 16021 = @Sfcnct VarOrder.T (81529%num) valid_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma valid_drive_bound : 16021 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma valid_drive_split : lo_module_0_stmts = valid_drive_prefix ++ (@Sfcnct VarOrder.T (81529%num) valid_driver_body) :: valid_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ valid_drive_bound) valid_drive_nth. reflexivity. Qed.
Lemma valid_reg_member : (81529%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma valid_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (81529%num)) valid_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma valid_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (81529%num)) valid_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma valid_drive_after : all (register_outside (81529%num)) valid_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma valid_initial_known : (81529%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma valid_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (81529%num)) nut_pending.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (81529%num) Member (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ valid_initial_known)).
Qed.
Strategy -100 [nut_pending nut_initial_known].
Definition word_driver_body : fexpr VarOrder.T := (@Eref VarOrder.T (81526%num)).
Definition word_decl_prefix := take 14866 lo_module_0_stmts.
Definition word_decl_suffix := drop 14867 lo_module_0_stmts.
Lemma word_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 14866 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (81527%num) 64 (1344%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma word_decl_bound : 14866 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma word_decl_split : lo_module_0_stmts = word_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (81527%num) 64 (1344%num))) :: word_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ word_decl_bound) word_decl_nth. reflexivity. Qed.
Definition word_drive_prefix := take 16022 lo_module_0_stmts.
Definition word_drive_suffix := drop 16023 lo_module_0_stmts.
Lemma word_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 16022 = @Sfcnct VarOrder.T (81527%num) word_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma word_drive_bound : 16022 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma word_drive_split : lo_module_0_stmts = word_drive_prefix ++ (@Sfcnct VarOrder.T (81527%num) word_driver_body) :: word_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ word_drive_bound) word_drive_nth. reflexivity. Qed.
Lemma word_reg_member : (81527%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma word_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (81527%num)) word_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma word_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (81527%num)) word_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma word_drive_after : all (register_outside (81527%num)) word_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma word_initial_known : (81527%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma word_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (81527%num)) nut_pending.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (81527%num) Member (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ word_initial_known)).
Qed.
Print Assumptions valid_decl_split.
Print Assumptions word_drive_split.
End DUTFrontendPipelineBindings.
