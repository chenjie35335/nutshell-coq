From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion X0ConnectionEquations.
Module MscratchRegisterBindings.
Strategy -100 [nut_pending nut_initial_known].
Definition mscratch_delay_driver_body : fexpr VarOrder.T := (@Eref VarOrder.T (41899%num)).
Definition mscratch_delay_decl_prefix := take 20889 lo_module_0_stmts.
Definition mscratch_delay_decl_suffix := drop 20890 lo_module_0_stmts.
Lemma mscratch_delay_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 20889 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (41900%num) 64 (41545%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma mscratch_delay_decl_bound : 20889 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mscratch_delay_decl_split : lo_module_0_stmts = mscratch_delay_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (41900%num) 64 (41545%num)))::mscratch_delay_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mscratch_delay_decl_bound) mscratch_delay_decl_nth. reflexivity. Qed.
Definition mscratch_delay_drive_prefix := take 21516 lo_module_0_stmts.
Definition mscratch_delay_drive_suffix := drop 21517 lo_module_0_stmts.
Lemma mscratch_delay_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 21516 = @Sfcnct VarOrder.T (41900%num) mscratch_delay_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma mscratch_delay_drive_bound : 21516 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mscratch_delay_drive_split : lo_module_0_stmts = mscratch_delay_drive_prefix ++ (@Sfcnct VarOrder.T (41900%num) mscratch_delay_driver_body)::mscratch_delay_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mscratch_delay_drive_bound) mscratch_delay_drive_nth. reflexivity. Qed.
Lemma mscratch_delay_is_reg : (41900%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mscratch_delay_initial_known : (41900%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma mscratch_delay_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (41900%num)) mscratch_delay_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mscratch_delay_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (41900%num)) mscratch_delay_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mscratch_delay_drive_after : all (register_outside (41900%num)) mscratch_delay_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Definition mscratch_dut_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (41544%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (41981%num))).
Definition mscratch_dut_decl_prefix := take 18988 lo_module_0_stmts.
Definition mscratch_dut_decl_suffix := drop 18989 lo_module_0_stmts.
Lemma mscratch_dut_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 18988 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (41899%num) 64 (41545%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma mscratch_dut_decl_bound : 18988 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mscratch_dut_decl_split : lo_module_0_stmts = mscratch_dut_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (41899%num) 64 (41545%num)))::mscratch_dut_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mscratch_dut_decl_bound) mscratch_dut_decl_nth. reflexivity. Qed.
Definition mscratch_dut_drive_prefix := take 21464 lo_module_0_stmts.
Definition mscratch_dut_drive_suffix := drop 21465 lo_module_0_stmts.
Lemma mscratch_dut_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 21464 = @Sfcnct VarOrder.T (41899%num) mscratch_dut_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma mscratch_dut_drive_bound : 21464 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mscratch_dut_drive_split : lo_module_0_stmts = mscratch_dut_drive_prefix ++ (@Sfcnct VarOrder.T (41899%num) mscratch_dut_driver_body)::mscratch_dut_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mscratch_dut_drive_bound) mscratch_dut_drive_nth. reflexivity. Qed.
Lemma mscratch_dut_is_reg : (41899%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mscratch_dut_initial_known : (41899%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma mscratch_dut_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (41899%num)) mscratch_dut_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mscratch_dut_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (41899%num)) mscratch_dut_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mscratch_dut_drive_after : all (register_outside (41899%num)) mscratch_dut_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Definition mscratch_reference_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (8902%num)) (@Eref VarOrder.T (9835%num)) (@Eref VarOrder.T (9834%num))).
Definition mscratch_reference_decl_prefix := take 54184 lo_module_0_stmts.
Definition mscratch_reference_decl_suffix := drop 54185 lo_module_0_stmts.
Lemma mscratch_reference_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 54184 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (9683%num) 64 (8903%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma mscratch_reference_decl_bound : 54184 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mscratch_reference_decl_split : lo_module_0_stmts = mscratch_reference_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (9683%num) 64 (8903%num)))::mscratch_reference_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mscratch_reference_decl_bound) mscratch_reference_decl_nth. reflexivity. Qed.
Definition mscratch_reference_drive_prefix := take 54569 lo_module_0_stmts.
Definition mscratch_reference_drive_suffix := drop 54570 lo_module_0_stmts.
Lemma mscratch_reference_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 54569 = @Sfcnct VarOrder.T (9683%num) mscratch_reference_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma mscratch_reference_drive_bound : 54569 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mscratch_reference_drive_split : lo_module_0_stmts = mscratch_reference_drive_prefix ++ (@Sfcnct VarOrder.T (9683%num) mscratch_reference_driver_body)::mscratch_reference_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mscratch_reference_drive_bound) mscratch_reference_drive_nth. reflexivity. Qed.
Lemma mscratch_reference_is_reg : (9683%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mscratch_reference_initial_known : (9683%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma mscratch_reference_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (9683%num)) mscratch_reference_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mscratch_reference_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (9683%num)) mscratch_reference_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mscratch_reference_drive_after : all (register_outside (9683%num)) mscratch_reference_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
End MscratchRegisterBindings.
