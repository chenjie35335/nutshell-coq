From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion.
Module DUTQueueHeadBindings.
Strategy -100 [nut_pending nut_initial_known].
Definition head_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (2%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]) (@Eref VarOrder.T (313%num))).
Definition head_decl_prefix := take 62046 lo_module_0_stmts.
Definition head_decl_suffix := drop 62047 lo_module_0_stmts.
Lemma head_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 62046 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (314%num) 2 (60%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma head_decl_bound : 62046 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma head_decl_split : lo_module_0_stmts = head_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (314%num) 2 (60%num))) :: head_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ head_decl_bound) head_decl_nth. reflexivity. Qed.
Definition head_drive_prefix := take 64941 lo_module_0_stmts.
Definition head_drive_suffix := drop 64942 lo_module_0_stmts.
Lemma head_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 64941 = @Sfcnct VarOrder.T (314%num) head_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma head_drive_bound : 64941 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma head_drive_split : lo_module_0_stmts = head_drive_prefix ++ (@Sfcnct VarOrder.T (314%num) head_driver_body) :: head_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ head_drive_bound) head_drive_nth. reflexivity. Qed.
Lemma head_reg_member : (314%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma head_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (314%num)) head_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma head_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (314%num)) head_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma head_drive_after : all (register_outside (314%num)) head_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma head_initial_known : (314%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma head_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (314%num)) nut_pending.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (314%num) Member (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ head_initial_known)).
Qed.
End DUTQueueHeadBindings.
