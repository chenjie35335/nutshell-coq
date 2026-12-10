From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion.
Module IBFOffsetRegisterBindings.
Strategy -100 [nut_pending nut_initial_known].
Definition offset_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (46571%num)) (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T (51291%num))).
Definition offset_decl_prefix := take 9714 lo_module_0_stmts.
Definition offset_decl_suffix := drop 9715 lo_module_0_stmts.
Lemma offset_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 9714 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (51292%num) 3 (46572%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma offset_decl_bound : 9714 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma offset_decl_split : lo_module_0_stmts = offset_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (51292%num) 3 (46572%num))) :: offset_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ offset_decl_bound) offset_decl_nth. reflexivity. Qed.
Definition offset_drive_prefix := take 10020 lo_module_0_stmts.
Definition offset_drive_suffix := drop 10021 lo_module_0_stmts.
Lemma offset_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 10020 = @Sfcnct VarOrder.T (51292%num) offset_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma offset_drive_bound : 10020 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma offset_drive_split : lo_module_0_stmts = offset_drive_prefix ++ (@Sfcnct VarOrder.T (51292%num) offset_driver_body) :: offset_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ offset_drive_bound) offset_drive_nth. reflexivity. Qed.
Lemma offset_reg_member : (51292%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma offset_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (51292%num)) offset_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma offset_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (51292%num)) offset_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma offset_drive_after : all (register_outside (51292%num)) offset_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions offset_drive_split.
Lemma offset_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 51292%num) (LoCircuit.LoCircuit.pending lo_module_0_stmts)=true.
Proof. vm_compute. reflexivity. Qed.
End IBFOffsetRegisterBindings.
