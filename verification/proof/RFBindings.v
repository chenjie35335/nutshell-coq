From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel LoRFRegisterFacts TLBRegisterProjection.
Module RFBindings.




Definition dut_rf_bank_ids : seq VarOrder.T := [::(45966%num);(45963%num);(45960%num);(45957%num);(45954%num);(45951%num);(45948%num);(45945%num);(45942%num);(45939%num);(45936%num);(45933%num);(45930%num);(45927%num);(45924%num);(45921%num);(45918%num);(45915%num);(45912%num);(45909%num);(45906%num);(45903%num);(45900%num);(45897%num);(45894%num);(45891%num);(45888%num);(45885%num);(45882%num);(45879%num);(45876%num);(45873%num)].
Definition rf1_id : VarOrder.T := (45963%num).
Definition rf1_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (8144%num)) (@Eref VarOrder.T (45962%num)) (@Eref VarOrder.T (45961%num))).
Definition rf1_driver_prefix := take 16673 lo_module_0_stmts.
Definition rf1_driver_suffix := drop 16674 lo_module_0_stmts.
Lemma rf1_driver_position : nth (@Sskip VarOrder.T) lo_module_0_stmts 16673 = @Sfcnct VarOrder.T rf1_id rf1_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma rf1_driver_bound : 16673 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma rf1_driver_split : lo_module_0_stmts = rf1_driver_prefix ++ (@Sfcnct VarOrder.T rf1_id rf1_driver_body) :: rf1_driver_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ rf1_driver_bound) rf1_driver_position. reflexivity. Qed.
Definition rf1_declaration_prefix := take 16267 lo_module_0_stmts.
Definition rf1_declaration_suffix := drop 16268 lo_module_0_stmts.
Lemma rf1_declaration_position : nth (@Sskip VarOrder.T) lo_module_0_stmts 16267 = @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register rf1_id 64 (8145%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma rf1_declaration_bound : 16267 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma rf1_declaration_split : lo_module_0_stmts = rf1_declaration_prefix ++ (@Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register rf1_id 64 (8145%num))) :: rf1_declaration_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ rf1_declaration_bound) rf1_declaration_position. reflexivity. Qed.
Lemma rf1_register_member : rf1_id \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma rf1_driver_no_later_write : all (register_outside rf1_id) rf1_driver_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma rf1_declaration_before_frame : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside rf1_id) rf1_declaration_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma rf1_declaration_after_frame : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside rf1_id) rf1_declaration_suffix = true.
Proof. vm_compute. reflexivity. Qed.
End RFBindings.
