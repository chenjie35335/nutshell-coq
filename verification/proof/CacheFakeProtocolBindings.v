From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion.
Module CacheFakeProtocolBindings.
Strategy -100 [nut_pending nut_initial_known].
Definition state_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (157%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (5590%num))).
Definition state_decl_prefix := take 59094 lo_module_0_stmts.
Definition state_decl_suffix := drop 59095 lo_module_0_stmts.
Lemma state_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 59094 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5591%num) 3 (158%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma state_decl_bound : 59094 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma state_decl_split : lo_module_0_stmts = state_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5591%num) 3 (158%num))) :: state_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ state_decl_bound) state_decl_nth. reflexivity. Qed.
Definition state_drive_prefix := take 59250 lo_module_0_stmts.
Definition state_drive_suffix := drop 59251 lo_module_0_stmts.
Lemma state_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 59250 = @Sfcnct VarOrder.T (5591%num) state_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma state_drive_bound : 59250 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma state_drive_split : lo_module_0_stmts = state_drive_prefix ++ (@Sfcnct VarOrder.T (5591%num) state_driver_body) :: state_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ state_drive_bound) state_drive_nth. reflexivity. Qed.
Lemma state_reg_member : (5591%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma state_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (5591%num)) state_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma state_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (5591%num)) state_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma state_drive_after : all (register_outside (5591%num)) state_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions state_drive_split.
Definition mmio_driver_body : fexpr VarOrder.T := (@Eref VarOrder.T (5588%num)).
Definition mmio_decl_prefix := take 59103 lo_module_0_stmts.
Definition mmio_decl_suffix := drop 59104 lo_module_0_stmts.
Lemma mmio_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 59103 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5589%num) 1 (158%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma mmio_decl_bound : 59103 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mmio_decl_split : lo_module_0_stmts = mmio_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5589%num) 1 (158%num))) :: mmio_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mmio_decl_bound) mmio_decl_nth. reflexivity. Qed.
Definition mmio_drive_prefix := take 59251 lo_module_0_stmts.
Definition mmio_drive_suffix := drop 59252 lo_module_0_stmts.
Lemma mmio_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 59251 = @Sfcnct VarOrder.T (5589%num) mmio_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma mmio_drive_bound : 59251 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mmio_drive_split : lo_module_0_stmts = mmio_drive_prefix ++ (@Sfcnct VarOrder.T (5589%num) mmio_driver_body) :: mmio_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mmio_drive_bound) mmio_drive_nth. reflexivity. Qed.
Lemma mmio_reg_member : (5589%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mmio_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (5589%num)) mmio_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mmio_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (5589%num)) mmio_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mmio_drive_after : all (register_outside (5589%num)) mmio_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions mmio_drive_split.
Definition need_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (157%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (5586%num))).
Definition need_decl_prefix := take 59105 lo_module_0_stmts.
Definition need_decl_suffix := drop 59106 lo_module_0_stmts.
Lemma need_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 59105 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5587%num) 1 (158%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma need_decl_bound : 59105 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma need_decl_split : lo_module_0_stmts = need_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5587%num) 1 (158%num))) :: need_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ need_decl_bound) need_decl_nth. reflexivity. Qed.
Definition need_drive_prefix := take 59252 lo_module_0_stmts.
Definition need_drive_suffix := drop 59253 lo_module_0_stmts.
Lemma need_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 59252 = @Sfcnct VarOrder.T (5587%num) need_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma need_drive_bound : 59252 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma need_drive_split : lo_module_0_stmts = need_drive_prefix ++ (@Sfcnct VarOrder.T (5587%num) need_driver_body) :: need_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ need_drive_bound) need_drive_nth. reflexivity. Qed.
Lemma need_reg_member : (5587%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma need_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (5587%num)) need_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma need_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (5587%num)) need_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma need_drive_after : all (register_outside (5587%num)) need_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions need_drive_split.
Definition already_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (157%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (5584%num))).
Definition already_decl_prefix := take 59114 lo_module_0_stmts.
Definition already_decl_suffix := drop 59115 lo_module_0_stmts.
Lemma already_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 59114 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5585%num) 1 (158%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma already_decl_bound : 59114 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma already_decl_split : lo_module_0_stmts = already_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5585%num) 1 (158%num))) :: already_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ already_decl_bound) already_decl_nth. reflexivity. Qed.
Definition already_drive_prefix := take 59253 lo_module_0_stmts.
Definition already_drive_suffix := drop 59254 lo_module_0_stmts.
Lemma already_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 59253 = @Sfcnct VarOrder.T (5585%num) already_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma already_drive_bound : 59253 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma already_drive_split : lo_module_0_stmts = already_drive_prefix ++ (@Sfcnct VarOrder.T (5585%num) already_driver_body) :: already_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ already_drive_bound) already_drive_nth. reflexivity. Qed.
Lemma already_reg_member : (5585%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma already_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (5585%num)) already_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma already_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (5585%num)) already_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma already_drive_after : all (register_outside (5585%num)) already_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions already_drive_split.
End CacheFakeProtocolBindings.
