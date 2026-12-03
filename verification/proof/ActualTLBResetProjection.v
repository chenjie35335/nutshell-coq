From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualTLBRegisterProjection LoRFRegisterFacts.
Module FC := LoCircuit.LoCircuit.
Module FR := LoFormalCircuit.LoFormalCircuit.
Module FF := LoRFRegisterFacts.LoRFRegisterFacts.
Definition tlb_enable_decl_prefix := take 59911 lo_module_0_stmts.
Definition tlb_enable_decl_suffix := drop 59912 lo_module_0_stmts.
Lemma tlb_enable_decl_bound : 59911 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma tlb_enable_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 59911 = lo_module_0_stmt_59911.
Proof. vm_compute. reflexivity. Qed.
Lemma tlb_enable_decl_split : lo_module_0_stmts = tlb_enable_decl_prefix ++
 @Sreg VarOrder.T (FF.inactive_self_register (4227%num) 1 (3624%num)) :: tlb_enable_decl_suffix.
Proof.
 have Split := tlb_sequence_split_at (@Sskip VarOrder.T) lo_module_0_stmts 59911 tlb_enable_decl_bound.
 rewrite tlb_enable_decl_nth in Split. exact Split.
Qed.
Lemma tlb_enable_no_earlier_decl : all (FF.reg_outside (4227%num)) tlb_enable_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma tlb_enable_no_later_decl : all (FF.reg_outside (4227%num)) tlb_enable_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Definition tlb_valid_decl_prefix := take 59912 lo_module_0_stmts.
Definition tlb_valid_decl_suffix := drop 59913 lo_module_0_stmts.
Lemma tlb_valid_decl_bound : 59912 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma tlb_valid_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 59912 = lo_module_0_stmt_59912.
Proof. vm_compute. reflexivity. Qed.
Lemma tlb_valid_decl_split : lo_module_0_stmts = tlb_valid_decl_prefix ++
 @Sreg VarOrder.T (FF.inactive_self_register (4281%num) 1 (3624%num)) :: tlb_valid_decl_suffix.
Proof.
 have Split := tlb_sequence_split_at (@Sskip VarOrder.T) lo_module_0_stmts 59912 tlb_valid_decl_bound.
 rewrite tlb_valid_decl_nth in Split. exact Split.
Qed.
Lemma tlb_valid_no_earlier_decl : all (FF.reg_outside (4281%num)) tlb_valid_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma tlb_valid_no_later_decl : all (FF.reg_outside (4281%num)) tlb_valid_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts tlb_enable_decl_prefix tlb_enable_decl_suffix tlb_valid_decl_prefix tlb_valid_decl_suffix.
Theorem tlb_full_enable_reset_projection choices phase path known store types raw fitted :
 FR.reset_and_fit choices phase path lo_module_0_stmts known store types raw = Some fitted ->
 Store.acc (4227%num) fitted = FC.fit (Fuint 1) (Store.acc (4227%num) raw).
Proof.
 move=> Run. rewrite tlb_enable_decl_split in Run.
 exact (FF.reset_and_fit_inactive_self choices phase path tlb_enable_decl_prefix tlb_enable_decl_suffix
 known store types raw fitted (4227%num) 1 (3624%num)
 tlb_enable_no_earlier_decl tlb_enable_no_later_decl Run).
Qed.
Theorem tlb_full_valid_reset_projection choices phase path known store types raw fitted :
 FR.reset_and_fit choices phase path lo_module_0_stmts known store types raw = Some fitted ->
 Store.acc (4281%num) fitted = FC.fit (Fuint 1) (Store.acc (4281%num) raw).
Proof.
 move=> Run. rewrite tlb_valid_decl_split in Run.
 exact (FF.reset_and_fit_inactive_self choices phase path tlb_valid_decl_prefix tlb_valid_decl_suffix
 known store types raw fitted (4281%num) 1 (3624%num)
 tlb_valid_no_earlier_decl tlb_valid_no_later_decl Run).
Qed.
Print Assumptions tlb_full_enable_reset_projection.
Print Assumptions tlb_full_valid_reset_projection.
