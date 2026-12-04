From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion.
From NutProof Require Import MisaUpdateExpressions.
Module MisaRegisterBindings.
Strategy -100 [nut_pending nut_initial_known].
Definition misa_delay_driver_body : fexpr VarOrder.T := (@Eref VarOrder.T (41911%num)).
Definition misa_delay_decl_prefix := take 20883 lo_module_0_stmts.
Definition misa_delay_decl_suffix := drop 20884 lo_module_0_stmts.
Lemma misa_delay_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 20883 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (41912%num) 64 (41545%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma misa_delay_decl_bound : 20883 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma misa_delay_decl_split : lo_module_0_stmts = misa_delay_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (41912%num) 64 (41545%num)))::misa_delay_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ misa_delay_decl_bound) misa_delay_decl_nth. reflexivity. Qed.
Definition misa_delay_drive_prefix := take 21510 lo_module_0_stmts.
Definition misa_delay_drive_suffix := drop 21511 lo_module_0_stmts.
Lemma misa_delay_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 21510 = @Sfcnct VarOrder.T (41912%num) misa_delay_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma misa_delay_drive_bound : 21510 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma misa_delay_drive_split : lo_module_0_stmts = misa_delay_drive_prefix ++ (@Sfcnct VarOrder.T (41912%num) misa_delay_driver_body)::misa_delay_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ misa_delay_drive_bound) misa_delay_drive_nth. reflexivity. Qed.
Lemma misa_delay_is_reg : (41912%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma misa_delay_initial_known : (41912%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma misa_delay_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (41912%num)) misa_delay_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma misa_delay_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (41912%num)) misa_delay_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma misa_delay_drive_after : all (register_outside (41912%num)) misa_delay_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Definition misa_dut_driver_body : fexpr VarOrder.T := MisaUpdateExpressions.MisaUpdateExpressions.reset_select.
Definition misa_dut_decl_prefix := take 18955 lo_module_0_stmts.
Definition misa_dut_decl_suffix := drop 18956 lo_module_0_stmts.
Lemma misa_dut_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 18955 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (41911%num) 64 (41545%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma misa_dut_decl_bound : 18955 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma misa_dut_decl_split : lo_module_0_stmts = misa_dut_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (41911%num) 64 (41545%num)))::misa_dut_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ misa_dut_decl_bound) misa_dut_decl_nth. reflexivity. Qed.
Definition misa_dut_drive_prefix := take 21456 lo_module_0_stmts.
Definition misa_dut_drive_suffix := drop 21457 lo_module_0_stmts.
Lemma misa_dut_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 21456 = @Sfcnct VarOrder.T (41911%num) misa_dut_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma misa_dut_drive_bound : 21456 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma misa_dut_drive_split : lo_module_0_stmts = misa_dut_drive_prefix ++ (@Sfcnct VarOrder.T (41911%num) misa_dut_driver_body)::misa_dut_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ misa_dut_drive_bound) misa_dut_drive_nth. reflexivity. Qed.
Lemma misa_dut_is_reg : (41911%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma misa_dut_initial_known : (41911%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma misa_dut_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (41911%num)) misa_dut_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma misa_dut_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (41911%num)) misa_dut_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma misa_dut_drive_after : all (register_outside (41911%num)) misa_dut_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Definition misa_reference_driver_body : fexpr VarOrder.T := MisaUpdateExpressions.MisaUpdateExpressions.reference_reset_select.
Definition misa_reference_decl_prefix := take 54177 lo_module_0_stmts.
Definition misa_reference_decl_suffix := drop 54178 lo_module_0_stmts.
Lemma misa_reference_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 54177 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (9697%num) 64 (8903%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma misa_reference_decl_bound : 54177 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma misa_reference_decl_split : lo_module_0_stmts = misa_reference_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (9697%num) 64 (8903%num)))::misa_reference_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ misa_reference_decl_bound) misa_reference_decl_nth. reflexivity. Qed.
Definition misa_reference_drive_prefix := take 54562 lo_module_0_stmts.
Definition misa_reference_drive_suffix := drop 54563 lo_module_0_stmts.
Lemma misa_reference_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 54562 = @Sfcnct VarOrder.T (9697%num) misa_reference_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma misa_reference_drive_bound : 54562 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma misa_reference_drive_split : lo_module_0_stmts = misa_reference_drive_prefix ++ (@Sfcnct VarOrder.T (9697%num) misa_reference_driver_body)::misa_reference_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ misa_reference_drive_bound) misa_reference_drive_nth. reflexivity. Qed.
Lemma misa_reference_is_reg : (9697%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma misa_reference_initial_known : (9697%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma misa_reference_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (9697%num)) misa_reference_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma misa_reference_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (9697%num)) misa_reference_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma misa_reference_drive_after : all (register_outside (9697%num)) misa_reference_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
End MisaRegisterBindings.
