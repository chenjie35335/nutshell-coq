From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion.
Module MstatusRegisterBindings.
Strategy -100 [nut_pending nut_initial_known].
Definition mstatus_delay_driver_body : fexpr VarOrder.T := (@Eref VarOrder.T (41901%num)).
Definition mstatus_delay_decl_prefix := take 20888 lo_module_0_stmts.
Definition mstatus_delay_decl_suffix := drop 20889 lo_module_0_stmts.
Lemma mstatus_delay_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 20888 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (41902%num) 64 (41545%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma mstatus_delay_decl_bound : 20888 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mstatus_delay_decl_split : lo_module_0_stmts = mstatus_delay_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (41902%num) 64 (41545%num)))::mstatus_delay_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mstatus_delay_decl_bound) mstatus_delay_decl_nth. reflexivity. Qed.
Definition mstatus_delay_drive_prefix := take 21515 lo_module_0_stmts.
Definition mstatus_delay_drive_suffix := drop 21516 lo_module_0_stmts.
Lemma mstatus_delay_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 21515 = @Sfcnct VarOrder.T (41902%num) mstatus_delay_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma mstatus_delay_drive_bound : 21515 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mstatus_delay_drive_split : lo_module_0_stmts = mstatus_delay_drive_prefix ++ (@Sfcnct VarOrder.T (41902%num) mstatus_delay_driver_body)::mstatus_delay_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mstatus_delay_drive_bound) mstatus_delay_drive_nth. reflexivity. Qed.
Lemma mstatus_delay_is_reg : (41902%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mstatus_delay_initial_known : (41902%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma mstatus_delay_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (41902%num)) mstatus_delay_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mstatus_delay_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (41902%num)) mstatus_delay_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mstatus_delay_drive_after : all (TLBRegisterProjection.register_outside (41902%num)) mstatus_delay_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Definition mstatus_dut_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (41544%num)) (@Econst VarOrder.T (Fuint 13) [::false;false;false;false;false;false;false;false;false;false;false;true;true]) (@Eref VarOrder.T (41984%num))).
Definition mstatus_dut_decl_prefix := take 18960 lo_module_0_stmts.
Definition mstatus_dut_decl_suffix := drop 18961 lo_module_0_stmts.
Lemma mstatus_dut_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 18960 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (41901%num) 64 (41545%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma mstatus_dut_decl_bound : 18960 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mstatus_dut_decl_split : lo_module_0_stmts = mstatus_dut_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (41901%num) 64 (41545%num)))::mstatus_dut_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mstatus_dut_decl_bound) mstatus_dut_decl_nth. reflexivity. Qed.
Definition mstatus_dut_drive_prefix := take 21461 lo_module_0_stmts.
Definition mstatus_dut_drive_suffix := drop 21462 lo_module_0_stmts.
Lemma mstatus_dut_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 21461 = @Sfcnct VarOrder.T (41901%num) mstatus_dut_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma mstatus_dut_drive_bound : 21461 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mstatus_dut_drive_split : lo_module_0_stmts = mstatus_dut_drive_prefix ++ (@Sfcnct VarOrder.T (41901%num) mstatus_dut_driver_body)::mstatus_dut_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mstatus_dut_drive_bound) mstatus_dut_drive_nth. reflexivity. Qed.
Lemma mstatus_dut_is_reg : (41901%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mstatus_dut_initial_known : (41901%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma mstatus_dut_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (41901%num)) mstatus_dut_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mstatus_dut_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (41901%num)) mstatus_dut_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mstatus_dut_drive_after : all (TLBRegisterProjection.register_outside (41901%num)) mstatus_dut_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Definition mstatus_reference_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (8902%num)) (@Eref VarOrder.T (9839%num)) (@Eref VarOrder.T (9838%num))).
Definition mstatus_reference_decl_prefix := take 54182 lo_module_0_stmts.
Definition mstatus_reference_decl_suffix := drop 54183 lo_module_0_stmts.
Lemma mstatus_reference_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 54182 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (9687%num) 64 (8903%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma mstatus_reference_decl_bound : 54182 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mstatus_reference_decl_split : lo_module_0_stmts = mstatus_reference_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (9687%num) 64 (8903%num)))::mstatus_reference_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mstatus_reference_decl_bound) mstatus_reference_decl_nth. reflexivity. Qed.
Definition mstatus_reference_drive_prefix := take 54567 lo_module_0_stmts.
Definition mstatus_reference_drive_suffix := drop 54568 lo_module_0_stmts.
Lemma mstatus_reference_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 54567 = @Sfcnct VarOrder.T (9687%num) mstatus_reference_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma mstatus_reference_drive_bound : 54567 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mstatus_reference_drive_split : lo_module_0_stmts = mstatus_reference_drive_prefix ++ (@Sfcnct VarOrder.T (9687%num) mstatus_reference_driver_body)::mstatus_reference_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mstatus_reference_drive_bound) mstatus_reference_drive_nth. reflexivity. Qed.
Lemma mstatus_reference_is_reg : (9687%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mstatus_reference_initial_known : (9687%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma mstatus_reference_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (9687%num)) mstatus_reference_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mstatus_reference_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (9687%num)) mstatus_reference_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mstatus_reference_drive_after : all (TLBRegisterProjection.register_outside (9687%num)) mstatus_reference_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
End MstatusRegisterBindings.

Print Assumptions MstatusRegisterBindings.mstatus_dut_drive_split.
Print Assumptions MstatusRegisterBindings.mstatus_reference_drive_split.
