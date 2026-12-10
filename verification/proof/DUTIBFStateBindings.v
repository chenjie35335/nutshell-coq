From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion.
Module DUTIBFStateBindings.
Strategy -100 [nut_pending nut_initial_known].
Definition state_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (46571%num)) (@Econst VarOrder.T (Fuint 2) [::false;false]) (@Eref VarOrder.T (51293%num))).
Definition state_decl_prefix := take 9704 lo_module_0_stmts.
Definition state_decl_suffix := drop 9705 lo_module_0_stmts.
Lemma state_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 9704 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (51294%num) 2 (46572%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma state_decl_bound : 9704 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma state_decl_split : lo_module_0_stmts = state_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (51294%num) 2 (46572%num))) :: state_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ state_decl_bound) state_decl_nth. reflexivity. Qed.
Definition state_drive_prefix := take 10019 lo_module_0_stmts.
Definition state_drive_suffix := drop 10020 lo_module_0_stmts.
Lemma state_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 10019 = @Sfcnct VarOrder.T (51294%num) state_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma state_drive_bound : 10019 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma state_drive_split : lo_module_0_stmts = state_drive_prefix ++ (@Sfcnct VarOrder.T (51294%num) state_driver_body) :: state_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ state_drive_bound) state_drive_nth. reflexivity. Qed.
Lemma state_reg_member : (51294%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma state_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (51294%num)) state_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma state_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (51294%num)) state_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma state_drive_after : all (register_outside (51294%num)) state_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions state_drive_split.
End DUTIBFStateBindings.
