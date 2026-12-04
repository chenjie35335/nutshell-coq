From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion.
Module CSRIdBindings.
Strategy -100 [nut_pending nut_initial_known].
(* backend_exu_csr_resultCSRWire_mhartid_REG; declaration and driver are distinct clock boundaries. *)
Definition mhartid_delay_driver_body : fexpr VarOrder.T := (@Eref VarOrder.T (41903%num)).
Definition mhartid_delay_decl_prefix := take 20887 lo_module_0_stmts.
Definition mhartid_delay_decl_suffix := drop 20888 lo_module_0_stmts.
Lemma mhartid_delay_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 20887 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (41904%num) 64 (41545%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma mhartid_delay_decl_bound : 20887 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mhartid_delay_decl_split : lo_module_0_stmts = mhartid_delay_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (41904%num) 64 (41545%num)))::mhartid_delay_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mhartid_delay_decl_bound) mhartid_delay_decl_nth. reflexivity. Qed.
Definition mhartid_delay_drive_prefix := take 21514 lo_module_0_stmts.
Definition mhartid_delay_drive_suffix := drop 21515 lo_module_0_stmts.
Lemma mhartid_delay_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 21514 = @Sfcnct VarOrder.T (41904%num) mhartid_delay_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma mhartid_delay_drive_bound : 21514 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mhartid_delay_drive_split : lo_module_0_stmts = mhartid_delay_drive_prefix ++ (@Sfcnct VarOrder.T (41904%num) mhartid_delay_driver_body)::mhartid_delay_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mhartid_delay_drive_bound) mhartid_delay_drive_nth. reflexivity. Qed.
Lemma mhartid_delay_is_reg : (41904%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mhartid_delay_initial_known : (41904%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma mhartid_delay_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (41904%num)) mhartid_delay_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mhartid_delay_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (41904%num)) mhartid_delay_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mhartid_delay_drive_after : all (register_outside (41904%num)) mhartid_delay_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
(* backend_exu_csr_mhartid; declaration and driver are distinct clock boundaries. *)
Definition mhartid_dut_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (41544%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (41903%num))).
Definition mhartid_dut_decl_prefix := take 18959 lo_module_0_stmts.
Definition mhartid_dut_decl_suffix := drop 18960 lo_module_0_stmts.
Lemma mhartid_dut_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 18959 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (41903%num) 64 (41545%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma mhartid_dut_decl_bound : 18959 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mhartid_dut_decl_split : lo_module_0_stmts = mhartid_dut_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (41903%num) 64 (41545%num)))::mhartid_dut_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mhartid_dut_decl_bound) mhartid_dut_decl_nth. reflexivity. Qed.
Definition mhartid_dut_drive_prefix := take 21460 lo_module_0_stmts.
Definition mhartid_dut_drive_suffix := drop 21461 lo_module_0_stmts.
Lemma mhartid_dut_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 21460 = @Sfcnct VarOrder.T (41903%num) mhartid_dut_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma mhartid_dut_drive_bound : 21460 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mhartid_dut_drive_split : lo_module_0_stmts = mhartid_dut_drive_prefix ++ (@Sfcnct VarOrder.T (41903%num) mhartid_dut_driver_body)::mhartid_dut_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mhartid_dut_drive_bound) mhartid_dut_drive_nth. reflexivity. Qed.
Lemma mhartid_dut_is_reg : (41903%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mhartid_dut_initial_known : (41903%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma mhartid_dut_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (41903%num)) mhartid_dut_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mhartid_dut_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (41903%num)) mhartid_dut_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mhartid_dut_drive_after : all (register_outside (41903%num)) mhartid_dut_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
(* backend_wbu_checker_specCore_state_csr_mhartid; declaration and driver are distinct clock boundaries. *)
Definition mhartid_reference_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (8902%num)) (@Eref VarOrder.T (9841%num)) (@Eref VarOrder.T (9840%num))).
Definition mhartid_reference_decl_prefix := take 54181 lo_module_0_stmts.
Definition mhartid_reference_decl_suffix := drop 54182 lo_module_0_stmts.
Lemma mhartid_reference_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 54181 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (9689%num) 64 (8903%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma mhartid_reference_decl_bound : 54181 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mhartid_reference_decl_split : lo_module_0_stmts = mhartid_reference_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (9689%num) 64 (8903%num)))::mhartid_reference_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mhartid_reference_decl_bound) mhartid_reference_decl_nth. reflexivity. Qed.
Definition mhartid_reference_drive_prefix := take 54566 lo_module_0_stmts.
Definition mhartid_reference_drive_suffix := drop 54567 lo_module_0_stmts.
Lemma mhartid_reference_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 54566 = @Sfcnct VarOrder.T (9689%num) mhartid_reference_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma mhartid_reference_drive_bound : 54566 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mhartid_reference_drive_split : lo_module_0_stmts = mhartid_reference_drive_prefix ++ (@Sfcnct VarOrder.T (9689%num) mhartid_reference_driver_body)::mhartid_reference_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mhartid_reference_drive_bound) mhartid_reference_drive_nth. reflexivity. Qed.
Lemma mhartid_reference_is_reg : (9689%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mhartid_reference_initial_known : (9689%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma mhartid_reference_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (9689%num)) mhartid_reference_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mhartid_reference_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (9689%num)) mhartid_reference_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mhartid_reference_drive_after : all (register_outside (9689%num)) mhartid_reference_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
(* backend_exu_csr_resultCSRWire_mimpid_REG; declaration and driver are distinct clock boundaries. *)
Definition mimpid_delay_driver_body : fexpr VarOrder.T := (@Eref VarOrder.T (41905%num)).
Definition mimpid_delay_decl_prefix := take 20886 lo_module_0_stmts.
Definition mimpid_delay_decl_suffix := drop 20887 lo_module_0_stmts.
Lemma mimpid_delay_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 20886 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (41906%num) 64 (41545%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma mimpid_delay_decl_bound : 20886 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mimpid_delay_decl_split : lo_module_0_stmts = mimpid_delay_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (41906%num) 64 (41545%num)))::mimpid_delay_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mimpid_delay_decl_bound) mimpid_delay_decl_nth. reflexivity. Qed.
Definition mimpid_delay_drive_prefix := take 21513 lo_module_0_stmts.
Definition mimpid_delay_drive_suffix := drop 21514 lo_module_0_stmts.
Lemma mimpid_delay_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 21513 = @Sfcnct VarOrder.T (41906%num) mimpid_delay_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma mimpid_delay_drive_bound : 21513 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mimpid_delay_drive_split : lo_module_0_stmts = mimpid_delay_drive_prefix ++ (@Sfcnct VarOrder.T (41906%num) mimpid_delay_driver_body)::mimpid_delay_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mimpid_delay_drive_bound) mimpid_delay_drive_nth. reflexivity. Qed.
Lemma mimpid_delay_is_reg : (41906%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mimpid_delay_initial_known : (41906%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma mimpid_delay_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (41906%num)) mimpid_delay_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mimpid_delay_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (41906%num)) mimpid_delay_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mimpid_delay_drive_after : all (register_outside (41906%num)) mimpid_delay_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
(* backend_exu_csr_mimpid; declaration and driver are distinct clock boundaries. *)
Definition mimpid_dut_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (41544%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (41905%num))).
Definition mimpid_dut_decl_prefix := take 18958 lo_module_0_stmts.
Definition mimpid_dut_decl_suffix := drop 18959 lo_module_0_stmts.
Lemma mimpid_dut_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 18958 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (41905%num) 64 (41545%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma mimpid_dut_decl_bound : 18958 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mimpid_dut_decl_split : lo_module_0_stmts = mimpid_dut_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (41905%num) 64 (41545%num)))::mimpid_dut_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mimpid_dut_decl_bound) mimpid_dut_decl_nth. reflexivity. Qed.
Definition mimpid_dut_drive_prefix := take 21459 lo_module_0_stmts.
Definition mimpid_dut_drive_suffix := drop 21460 lo_module_0_stmts.
Lemma mimpid_dut_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 21459 = @Sfcnct VarOrder.T (41905%num) mimpid_dut_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma mimpid_dut_drive_bound : 21459 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mimpid_dut_drive_split : lo_module_0_stmts = mimpid_dut_drive_prefix ++ (@Sfcnct VarOrder.T (41905%num) mimpid_dut_driver_body)::mimpid_dut_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mimpid_dut_drive_bound) mimpid_dut_drive_nth. reflexivity. Qed.
Lemma mimpid_dut_is_reg : (41905%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mimpid_dut_initial_known : (41905%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma mimpid_dut_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (41905%num)) mimpid_dut_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mimpid_dut_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (41905%num)) mimpid_dut_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mimpid_dut_drive_after : all (register_outside (41905%num)) mimpid_dut_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
(* backend_wbu_checker_specCore_state_csr_mimpid; declaration and driver are distinct clock boundaries. *)
Definition mimpid_reference_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (8902%num)) (@Eref VarOrder.T (9843%num)) (@Eref VarOrder.T (9842%num))).
Definition mimpid_reference_decl_prefix := take 54180 lo_module_0_stmts.
Definition mimpid_reference_decl_suffix := drop 54181 lo_module_0_stmts.
Lemma mimpid_reference_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 54180 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (9691%num) 64 (8903%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma mimpid_reference_decl_bound : 54180 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mimpid_reference_decl_split : lo_module_0_stmts = mimpid_reference_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (9691%num) 64 (8903%num)))::mimpid_reference_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mimpid_reference_decl_bound) mimpid_reference_decl_nth. reflexivity. Qed.
Definition mimpid_reference_drive_prefix := take 54565 lo_module_0_stmts.
Definition mimpid_reference_drive_suffix := drop 54566 lo_module_0_stmts.
Lemma mimpid_reference_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 54565 = @Sfcnct VarOrder.T (9691%num) mimpid_reference_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma mimpid_reference_drive_bound : 54565 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mimpid_reference_drive_split : lo_module_0_stmts = mimpid_reference_drive_prefix ++ (@Sfcnct VarOrder.T (9691%num) mimpid_reference_driver_body)::mimpid_reference_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mimpid_reference_drive_bound) mimpid_reference_drive_nth. reflexivity. Qed.
Lemma mimpid_reference_is_reg : (9691%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mimpid_reference_initial_known : (9691%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma mimpid_reference_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (9691%num)) mimpid_reference_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mimpid_reference_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (9691%num)) mimpid_reference_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mimpid_reference_drive_after : all (register_outside (9691%num)) mimpid_reference_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
(* backend_exu_csr_resultCSRWire_marchid_REG; declaration and driver are distinct clock boundaries. *)
Definition marchid_delay_driver_body : fexpr VarOrder.T := (@Eref VarOrder.T (41907%num)).
Definition marchid_delay_decl_prefix := take 20885 lo_module_0_stmts.
Definition marchid_delay_decl_suffix := drop 20886 lo_module_0_stmts.
Lemma marchid_delay_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 20885 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (41908%num) 64 (41545%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma marchid_delay_decl_bound : 20885 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma marchid_delay_decl_split : lo_module_0_stmts = marchid_delay_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (41908%num) 64 (41545%num)))::marchid_delay_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ marchid_delay_decl_bound) marchid_delay_decl_nth. reflexivity. Qed.
Definition marchid_delay_drive_prefix := take 21512 lo_module_0_stmts.
Definition marchid_delay_drive_suffix := drop 21513 lo_module_0_stmts.
Lemma marchid_delay_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 21512 = @Sfcnct VarOrder.T (41908%num) marchid_delay_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma marchid_delay_drive_bound : 21512 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma marchid_delay_drive_split : lo_module_0_stmts = marchid_delay_drive_prefix ++ (@Sfcnct VarOrder.T (41908%num) marchid_delay_driver_body)::marchid_delay_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ marchid_delay_drive_bound) marchid_delay_drive_nth. reflexivity. Qed.
Lemma marchid_delay_is_reg : (41908%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma marchid_delay_initial_known : (41908%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma marchid_delay_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (41908%num)) marchid_delay_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma marchid_delay_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (41908%num)) marchid_delay_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma marchid_delay_drive_after : all (register_outside (41908%num)) marchid_delay_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
(* backend_exu_csr_marchid; declaration and driver are distinct clock boundaries. *)
Definition marchid_dut_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (41544%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (41907%num))).
Definition marchid_dut_decl_prefix := take 18957 lo_module_0_stmts.
Definition marchid_dut_decl_suffix := drop 18958 lo_module_0_stmts.
Lemma marchid_dut_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 18957 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (41907%num) 64 (41545%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma marchid_dut_decl_bound : 18957 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma marchid_dut_decl_split : lo_module_0_stmts = marchid_dut_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (41907%num) 64 (41545%num)))::marchid_dut_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ marchid_dut_decl_bound) marchid_dut_decl_nth. reflexivity. Qed.
Definition marchid_dut_drive_prefix := take 21458 lo_module_0_stmts.
Definition marchid_dut_drive_suffix := drop 21459 lo_module_0_stmts.
Lemma marchid_dut_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 21458 = @Sfcnct VarOrder.T (41907%num) marchid_dut_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma marchid_dut_drive_bound : 21458 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma marchid_dut_drive_split : lo_module_0_stmts = marchid_dut_drive_prefix ++ (@Sfcnct VarOrder.T (41907%num) marchid_dut_driver_body)::marchid_dut_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ marchid_dut_drive_bound) marchid_dut_drive_nth. reflexivity. Qed.
Lemma marchid_dut_is_reg : (41907%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma marchid_dut_initial_known : (41907%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma marchid_dut_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (41907%num)) marchid_dut_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma marchid_dut_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (41907%num)) marchid_dut_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma marchid_dut_drive_after : all (register_outside (41907%num)) marchid_dut_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
(* backend_wbu_checker_specCore_state_csr_marchid; declaration and driver are distinct clock boundaries. *)
Definition marchid_reference_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (8902%num)) (@Eref VarOrder.T (9845%num)) (@Eref VarOrder.T (9844%num))).
Definition marchid_reference_decl_prefix := take 54179 lo_module_0_stmts.
Definition marchid_reference_decl_suffix := drop 54180 lo_module_0_stmts.
Lemma marchid_reference_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 54179 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (9693%num) 64 (8903%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma marchid_reference_decl_bound : 54179 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma marchid_reference_decl_split : lo_module_0_stmts = marchid_reference_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (9693%num) 64 (8903%num)))::marchid_reference_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ marchid_reference_decl_bound) marchid_reference_decl_nth. reflexivity. Qed.
Definition marchid_reference_drive_prefix := take 54564 lo_module_0_stmts.
Definition marchid_reference_drive_suffix := drop 54565 lo_module_0_stmts.
Lemma marchid_reference_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 54564 = @Sfcnct VarOrder.T (9693%num) marchid_reference_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma marchid_reference_drive_bound : 54564 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma marchid_reference_drive_split : lo_module_0_stmts = marchid_reference_drive_prefix ++ (@Sfcnct VarOrder.T (9693%num) marchid_reference_driver_body)::marchid_reference_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ marchid_reference_drive_bound) marchid_reference_drive_nth. reflexivity. Qed.
Lemma marchid_reference_is_reg : (9693%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma marchid_reference_initial_known : (9693%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma marchid_reference_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (9693%num)) marchid_reference_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma marchid_reference_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (9693%num)) marchid_reference_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma marchid_reference_drive_after : all (register_outside (9693%num)) marchid_reference_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
(* backend_exu_csr_resultCSRWire_mvendorid_REG; declaration and driver are distinct clock boundaries. *)
Definition mvendorid_delay_driver_body : fexpr VarOrder.T := (@Eref VarOrder.T (41909%num)).
Definition mvendorid_delay_decl_prefix := take 20884 lo_module_0_stmts.
Definition mvendorid_delay_decl_suffix := drop 20885 lo_module_0_stmts.
Lemma mvendorid_delay_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 20884 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (41910%num) 64 (41545%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma mvendorid_delay_decl_bound : 20884 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mvendorid_delay_decl_split : lo_module_0_stmts = mvendorid_delay_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (41910%num) 64 (41545%num)))::mvendorid_delay_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mvendorid_delay_decl_bound) mvendorid_delay_decl_nth. reflexivity. Qed.
Definition mvendorid_delay_drive_prefix := take 21511 lo_module_0_stmts.
Definition mvendorid_delay_drive_suffix := drop 21512 lo_module_0_stmts.
Lemma mvendorid_delay_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 21511 = @Sfcnct VarOrder.T (41910%num) mvendorid_delay_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma mvendorid_delay_drive_bound : 21511 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mvendorid_delay_drive_split : lo_module_0_stmts = mvendorid_delay_drive_prefix ++ (@Sfcnct VarOrder.T (41910%num) mvendorid_delay_driver_body)::mvendorid_delay_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mvendorid_delay_drive_bound) mvendorid_delay_drive_nth. reflexivity. Qed.
Lemma mvendorid_delay_is_reg : (41910%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mvendorid_delay_initial_known : (41910%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma mvendorid_delay_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (41910%num)) mvendorid_delay_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mvendorid_delay_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (41910%num)) mvendorid_delay_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mvendorid_delay_drive_after : all (register_outside (41910%num)) mvendorid_delay_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
(* backend_exu_csr_mvendorid; declaration and driver are distinct clock boundaries. *)
Definition mvendorid_dut_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (41544%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (41909%num))).
Definition mvendorid_dut_decl_prefix := take 18956 lo_module_0_stmts.
Definition mvendorid_dut_decl_suffix := drop 18957 lo_module_0_stmts.
Lemma mvendorid_dut_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 18956 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (41909%num) 64 (41545%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma mvendorid_dut_decl_bound : 18956 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mvendorid_dut_decl_split : lo_module_0_stmts = mvendorid_dut_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (41909%num) 64 (41545%num)))::mvendorid_dut_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mvendorid_dut_decl_bound) mvendorid_dut_decl_nth. reflexivity. Qed.
Definition mvendorid_dut_drive_prefix := take 21457 lo_module_0_stmts.
Definition mvendorid_dut_drive_suffix := drop 21458 lo_module_0_stmts.
Lemma mvendorid_dut_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 21457 = @Sfcnct VarOrder.T (41909%num) mvendorid_dut_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma mvendorid_dut_drive_bound : 21457 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mvendorid_dut_drive_split : lo_module_0_stmts = mvendorid_dut_drive_prefix ++ (@Sfcnct VarOrder.T (41909%num) mvendorid_dut_driver_body)::mvendorid_dut_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mvendorid_dut_drive_bound) mvendorid_dut_drive_nth. reflexivity. Qed.
Lemma mvendorid_dut_is_reg : (41909%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mvendorid_dut_initial_known : (41909%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma mvendorid_dut_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (41909%num)) mvendorid_dut_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mvendorid_dut_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (41909%num)) mvendorid_dut_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mvendorid_dut_drive_after : all (register_outside (41909%num)) mvendorid_dut_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
(* backend_wbu_checker_specCore_state_csr_mvendorid; declaration and driver are distinct clock boundaries. *)
Definition mvendorid_reference_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (8902%num)) (@Eref VarOrder.T (9847%num)) (@Eref VarOrder.T (9846%num))).
Definition mvendorid_reference_decl_prefix := take 54178 lo_module_0_stmts.
Definition mvendorid_reference_decl_suffix := drop 54179 lo_module_0_stmts.
Lemma mvendorid_reference_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 54178 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (9695%num) 64 (8903%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma mvendorid_reference_decl_bound : 54178 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mvendorid_reference_decl_split : lo_module_0_stmts = mvendorid_reference_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (9695%num) 64 (8903%num)))::mvendorid_reference_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mvendorid_reference_decl_bound) mvendorid_reference_decl_nth. reflexivity. Qed.
Definition mvendorid_reference_drive_prefix := take 54563 lo_module_0_stmts.
Definition mvendorid_reference_drive_suffix := drop 54564 lo_module_0_stmts.
Lemma mvendorid_reference_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 54563 = @Sfcnct VarOrder.T (9695%num) mvendorid_reference_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma mvendorid_reference_drive_bound : 54563 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mvendorid_reference_drive_split : lo_module_0_stmts = mvendorid_reference_drive_prefix ++ (@Sfcnct VarOrder.T (9695%num) mvendorid_reference_driver_body)::mvendorid_reference_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mvendorid_reference_drive_bound) mvendorid_reference_drive_nth. reflexivity. Qed.
Lemma mvendorid_reference_is_reg : (9695%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mvendorid_reference_initial_known : (9695%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma mvendorid_reference_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (9695%num)) mvendorid_reference_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mvendorid_reference_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (9695%num)) mvendorid_reference_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mvendorid_reference_drive_after : all (register_outside (9695%num)) mvendorid_reference_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids.
Lemma mhartid_delay_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (41904%num)) nut_pending.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (41904%num) Member (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ mhartid_delay_initial_known)).
Qed.
Lemma mhartid_dut_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (41903%num)) nut_pending.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (41903%num) Member (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ mhartid_dut_initial_known)).
Qed.
Lemma mhartid_reference_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (9689%num)) nut_pending.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (9689%num) Member (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ mhartid_reference_initial_known)).
Qed.
Lemma mimpid_delay_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (41906%num)) nut_pending.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (41906%num) Member (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ mimpid_delay_initial_known)).
Qed.
Lemma mimpid_dut_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (41905%num)) nut_pending.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (41905%num) Member (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ mimpid_dut_initial_known)).
Qed.
Lemma mimpid_reference_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (9691%num)) nut_pending.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (9691%num) Member (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ mimpid_reference_initial_known)).
Qed.
Lemma marchid_delay_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (41908%num)) nut_pending.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (41908%num) Member (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ marchid_delay_initial_known)).
Qed.
Lemma marchid_dut_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (41907%num)) nut_pending.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (41907%num) Member (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ marchid_dut_initial_known)).
Qed.
Lemma marchid_reference_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (9693%num)) nut_pending.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (9693%num) Member (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ marchid_reference_initial_known)).
Qed.
Lemma mvendorid_delay_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (41910%num)) nut_pending.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (41910%num) Member (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ mvendorid_delay_initial_known)).
Qed.
Lemma mvendorid_dut_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (41909%num)) nut_pending.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (41909%num) Member (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ mvendorid_dut_initial_known)).
Qed.
Lemma mvendorid_reference_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (9695%num)) nut_pending.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (9695%num) Member (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ mvendorid_reference_initial_known)).
Qed.
End CSRIdBindings.
