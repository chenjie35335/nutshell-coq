From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion.
Module FetchQueuePNPCRegisterBindings.
Strategy -100 [nut_pending nut_initial_known].
Definition head_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (46399%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]) (@Eref VarOrder.T (47262%num))).
Definition head_decl_prefix := take 13768 lo_module_0_stmts.
Definition head_decl_suffix := drop 13769 lo_module_0_stmts.
Lemma head_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 13768 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (47263%num) 2 (46400%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma head_decl_bound : 13768 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma head_decl_split : lo_module_0_stmts = head_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (47263%num) 2 (46400%num))) :: head_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ head_decl_bound) head_decl_nth. reflexivity. Qed.
Definition head_drive_prefix := take 14854 lo_module_0_stmts.
Definition head_drive_suffix := drop 14855 lo_module_0_stmts.
Lemma head_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 14854 = @Sfcnct VarOrder.T (47263%num) head_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma head_drive_bound : 14854 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma head_drive_split : lo_module_0_stmts = head_drive_prefix ++ (@Sfcnct VarOrder.T (47263%num) head_driver_body) :: head_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ head_drive_bound) head_drive_nth. reflexivity. Qed.
Lemma head_reg_member : (47263%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma head_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (47263%num)) head_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma head_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (47263%num)) head_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma head_drive_after : all (register_outside (47263%num)) head_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions head_drive_split.
Definition tail_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (46399%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]) (@Eref VarOrder.T (47260%num))).
Definition tail_decl_prefix := take 13769 lo_module_0_stmts.
Definition tail_decl_suffix := drop 13770 lo_module_0_stmts.
Lemma tail_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 13769 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (47261%num) 2 (46400%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma tail_decl_bound : 13769 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma tail_decl_split : lo_module_0_stmts = tail_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (47261%num) 2 (46400%num))) :: tail_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ tail_decl_bound) tail_decl_nth. reflexivity. Qed.
Definition tail_drive_prefix := take 14855 lo_module_0_stmts.
Definition tail_drive_suffix := drop 14856 lo_module_0_stmts.
Lemma tail_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 14855 = @Sfcnct VarOrder.T (47261%num) tail_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma tail_drive_bound : 14855 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma tail_drive_split : lo_module_0_stmts = tail_drive_prefix ++ (@Sfcnct VarOrder.T (47261%num) tail_driver_body) :: tail_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ tail_drive_bound) tail_drive_nth. reflexivity. Qed.
Lemma tail_reg_member : (47261%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma tail_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (47261%num)) tail_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma tail_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (47261%num)) tail_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma tail_drive_after : all (register_outside (47261%num)) tail_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions tail_drive_split.
Definition full_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (46399%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (47258%num))).
Definition full_decl_prefix := take 13770 lo_module_0_stmts.
Definition full_decl_suffix := drop 13771 lo_module_0_stmts.
Lemma full_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 13770 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (47259%num) 1 (46400%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma full_decl_bound : 13770 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma full_decl_split : lo_module_0_stmts = full_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (47259%num) 1 (46400%num))) :: full_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ full_decl_bound) full_decl_nth. reflexivity. Qed.
Definition full_drive_prefix := take 14856 lo_module_0_stmts.
Definition full_drive_suffix := drop 14857 lo_module_0_stmts.
Lemma full_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 14856 = @Sfcnct VarOrder.T (47259%num) full_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma full_drive_bound : 14856 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma full_drive_split : lo_module_0_stmts = full_drive_prefix ++ (@Sfcnct VarOrder.T (47259%num) full_driver_body) :: full_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ full_drive_bound) full_drive_nth. reflexivity. Qed.
Lemma full_reg_member : (47259%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma full_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (47259%num)) full_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma full_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (47259%num)) full_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma full_drive_after : all (register_outside (47259%num)) full_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions full_drive_split.
Definition word0_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (46399%num)) (@Eref VarOrder.T (47730%num)) (@Eref VarOrder.T (47729%num))).
Definition word0_decl_prefix := take 13612 lo_module_0_stmts.
Definition word0_decl_suffix := drop 13613 lo_module_0_stmts.
Lemma word0_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 13612 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (47731%num) 64 (46400%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma word0_decl_bound : 13612 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma word0_decl_split : lo_module_0_stmts = word0_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (47731%num) 64 (46400%num))) :: word0_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ word0_decl_bound) word0_decl_nth. reflexivity. Qed.
Definition word0_drive_prefix := take 14698 lo_module_0_stmts.
Definition word0_drive_suffix := drop 14699 lo_module_0_stmts.
Lemma word0_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 14698 = @Sfcnct VarOrder.T (47731%num) word0_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma word0_drive_bound : 14698 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma word0_drive_split : lo_module_0_stmts = word0_drive_prefix ++ (@Sfcnct VarOrder.T (47731%num) word0_driver_body) :: word0_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ word0_drive_bound) word0_drive_nth. reflexivity. Qed.
Lemma word0_reg_member : (47731%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma word0_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (47731%num)) word0_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma word0_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (47731%num)) word0_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma word0_drive_after : all (register_outside (47731%num)) word0_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions word0_drive_split.
Definition word1_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (46399%num)) (@Eref VarOrder.T (47613%num)) (@Eref VarOrder.T (47612%num))).
Definition word1_decl_prefix := take 13651 lo_module_0_stmts.
Definition word1_decl_suffix := drop 13652 lo_module_0_stmts.
Lemma word1_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 13651 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (47614%num) 64 (46400%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma word1_decl_bound : 13651 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma word1_decl_split : lo_module_0_stmts = word1_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (47614%num) 64 (46400%num))) :: word1_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ word1_decl_bound) word1_decl_nth. reflexivity. Qed.
Definition word1_drive_prefix := take 14737 lo_module_0_stmts.
Definition word1_drive_suffix := drop 14738 lo_module_0_stmts.
Lemma word1_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 14737 = @Sfcnct VarOrder.T (47614%num) word1_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma word1_drive_bound : 14737 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma word1_drive_split : lo_module_0_stmts = word1_drive_prefix ++ (@Sfcnct VarOrder.T (47614%num) word1_driver_body) :: word1_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ word1_drive_bound) word1_drive_nth. reflexivity. Qed.
Lemma word1_reg_member : (47614%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma word1_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (47614%num)) word1_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma word1_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (47614%num)) word1_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma word1_drive_after : all (register_outside (47614%num)) word1_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions word1_drive_split.
Definition word2_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (46399%num)) (@Eref VarOrder.T (47496%num)) (@Eref VarOrder.T (47495%num))).
Definition word2_decl_prefix := take 13690 lo_module_0_stmts.
Definition word2_decl_suffix := drop 13691 lo_module_0_stmts.
Lemma word2_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 13690 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (47497%num) 64 (46400%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma word2_decl_bound : 13690 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma word2_decl_split : lo_module_0_stmts = word2_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (47497%num) 64 (46400%num))) :: word2_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ word2_decl_bound) word2_decl_nth. reflexivity. Qed.
Definition word2_drive_prefix := take 14776 lo_module_0_stmts.
Definition word2_drive_suffix := drop 14777 lo_module_0_stmts.
Lemma word2_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 14776 = @Sfcnct VarOrder.T (47497%num) word2_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma word2_drive_bound : 14776 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma word2_drive_split : lo_module_0_stmts = word2_drive_prefix ++ (@Sfcnct VarOrder.T (47497%num) word2_driver_body) :: word2_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ word2_drive_bound) word2_drive_nth. reflexivity. Qed.
Lemma word2_reg_member : (47497%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma word2_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (47497%num)) word2_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma word2_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (47497%num)) word2_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma word2_drive_after : all (register_outside (47497%num)) word2_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions word2_drive_split.
Definition word3_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (46399%num)) (@Eref VarOrder.T (47379%num)) (@Eref VarOrder.T (47378%num))).
Definition word3_decl_prefix := take 13729 lo_module_0_stmts.
Definition word3_decl_suffix := drop 13730 lo_module_0_stmts.
Lemma word3_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 13729 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (47380%num) 64 (46400%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma word3_decl_bound : 13729 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma word3_decl_split : lo_module_0_stmts = word3_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (47380%num) 64 (46400%num))) :: word3_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ word3_decl_bound) word3_decl_nth. reflexivity. Qed.
Definition word3_drive_prefix := take 14815 lo_module_0_stmts.
Definition word3_drive_suffix := drop 14816 lo_module_0_stmts.
Lemma word3_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 14815 = @Sfcnct VarOrder.T (47380%num) word3_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma word3_drive_bound : 14815 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma word3_drive_split : lo_module_0_stmts = word3_drive_prefix ++ (@Sfcnct VarOrder.T (47380%num) word3_driver_body) :: word3_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ word3_drive_bound) word3_drive_nth. reflexivity. Qed.
Lemma word3_reg_member : (47380%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma word3_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (47380%num)) word3_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma word3_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (47380%num)) word3_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma word3_drive_after : all (register_outside (47380%num)) word3_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions word3_drive_split.
Definition pc0_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (46399%num)) (@Eref VarOrder.T (47724%num)) (@Eref VarOrder.T (47723%num))).
Definition pc0_decl_prefix := take 13614 lo_module_0_stmts.
Definition pc0_decl_suffix := drop 13615 lo_module_0_stmts.
Lemma pc0_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 13614 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (47725%num) 39 (46400%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma pc0_decl_bound : 13614 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma pc0_decl_split : lo_module_0_stmts = pc0_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (47725%num) 39 (46400%num))) :: pc0_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ pc0_decl_bound) pc0_decl_nth. reflexivity. Qed.
Definition pc0_drive_prefix := take 14700 lo_module_0_stmts.
Definition pc0_drive_suffix := drop 14701 lo_module_0_stmts.
Lemma pc0_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 14700 = @Sfcnct VarOrder.T (47725%num) pc0_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma pc0_drive_bound : 14700 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma pc0_drive_split : lo_module_0_stmts = pc0_drive_prefix ++ (@Sfcnct VarOrder.T (47725%num) pc0_driver_body) :: pc0_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ pc0_drive_bound) pc0_drive_nth. reflexivity. Qed.
Lemma pc0_reg_member : (47725%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma pc0_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (47725%num)) pc0_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma pc0_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (47725%num)) pc0_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma pc0_drive_after : all (register_outside (47725%num)) pc0_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions pc0_drive_split.
Definition pc1_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (46399%num)) (@Eref VarOrder.T (47607%num)) (@Eref VarOrder.T (47606%num))).
Definition pc1_decl_prefix := take 13653 lo_module_0_stmts.
Definition pc1_decl_suffix := drop 13654 lo_module_0_stmts.
Lemma pc1_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 13653 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (47608%num) 39 (46400%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma pc1_decl_bound : 13653 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma pc1_decl_split : lo_module_0_stmts = pc1_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (47608%num) 39 (46400%num))) :: pc1_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ pc1_decl_bound) pc1_decl_nth. reflexivity. Qed.
Definition pc1_drive_prefix := take 14739 lo_module_0_stmts.
Definition pc1_drive_suffix := drop 14740 lo_module_0_stmts.
Lemma pc1_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 14739 = @Sfcnct VarOrder.T (47608%num) pc1_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma pc1_drive_bound : 14739 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma pc1_drive_split : lo_module_0_stmts = pc1_drive_prefix ++ (@Sfcnct VarOrder.T (47608%num) pc1_driver_body) :: pc1_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ pc1_drive_bound) pc1_drive_nth. reflexivity. Qed.
Lemma pc1_reg_member : (47608%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma pc1_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (47608%num)) pc1_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma pc1_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (47608%num)) pc1_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma pc1_drive_after : all (register_outside (47608%num)) pc1_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions pc1_drive_split.
Definition pc2_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (46399%num)) (@Eref VarOrder.T (47490%num)) (@Eref VarOrder.T (47489%num))).
Definition pc2_decl_prefix := take 13692 lo_module_0_stmts.
Definition pc2_decl_suffix := drop 13693 lo_module_0_stmts.
Lemma pc2_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 13692 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (47491%num) 39 (46400%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma pc2_decl_bound : 13692 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma pc2_decl_split : lo_module_0_stmts = pc2_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (47491%num) 39 (46400%num))) :: pc2_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ pc2_decl_bound) pc2_decl_nth. reflexivity. Qed.
Definition pc2_drive_prefix := take 14778 lo_module_0_stmts.
Definition pc2_drive_suffix := drop 14779 lo_module_0_stmts.
Lemma pc2_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 14778 = @Sfcnct VarOrder.T (47491%num) pc2_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma pc2_drive_bound : 14778 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma pc2_drive_split : lo_module_0_stmts = pc2_drive_prefix ++ (@Sfcnct VarOrder.T (47491%num) pc2_driver_body) :: pc2_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ pc2_drive_bound) pc2_drive_nth. reflexivity. Qed.
Lemma pc2_reg_member : (47491%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma pc2_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (47491%num)) pc2_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma pc2_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (47491%num)) pc2_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma pc2_drive_after : all (register_outside (47491%num)) pc2_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions pc2_drive_split.
Definition pc3_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (46399%num)) (@Eref VarOrder.T (47373%num)) (@Eref VarOrder.T (47372%num))).
Definition pc3_decl_prefix := take 13731 lo_module_0_stmts.
Definition pc3_decl_suffix := drop 13732 lo_module_0_stmts.
Lemma pc3_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 13731 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (47374%num) 39 (46400%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma pc3_decl_bound : 13731 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma pc3_decl_split : lo_module_0_stmts = pc3_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (47374%num) 39 (46400%num))) :: pc3_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ pc3_decl_bound) pc3_decl_nth. reflexivity. Qed.
Definition pc3_drive_prefix := take 14817 lo_module_0_stmts.
Definition pc3_drive_suffix := drop 14818 lo_module_0_stmts.
Lemma pc3_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 14817 = @Sfcnct VarOrder.T (47374%num) pc3_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma pc3_drive_bound : 14817 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma pc3_drive_split : lo_module_0_stmts = pc3_drive_prefix ++ (@Sfcnct VarOrder.T (47374%num) pc3_driver_body) :: pc3_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ pc3_drive_bound) pc3_drive_nth. reflexivity. Qed.
Lemma pc3_reg_member : (47374%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma pc3_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (47374%num)) pc3_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma pc3_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (47374%num)) pc3_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma pc3_drive_after : all (register_outside (47374%num)) pc3_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions pc3_drive_split.
End FetchQueuePNPCRegisterBindings.
