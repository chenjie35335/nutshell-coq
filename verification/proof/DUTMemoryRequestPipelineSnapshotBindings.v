From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic OriginalX0Assertion
 LoRFRegisterFacts TLBRegisterProjection.
Module DUTMemoryRequestPipelineSnapshotBindings.


Strategy -100 [nut_pending nut_initial_known].
Inductive lane := Address | Entry3 | Entry2 | Entry1 | Entry0.
Definition reg (l:lane) : VarOrder.T := match l with Address=>3564%num | Entry3=>3568%num | Entry2=>3570%num | Entry1=>3572%num | Entry0=>3574%num end.
Definition width (l:lane) : nat := match l with Address=>39 | Entry3=>121 | Entry2=>121 | Entry1=>121 | Entry0=>121 end.
Definition clock (l:lane) : VarOrder.T := match l with Address=>108%num | Entry3=>108%num | Entry2=>108%num | Entry1=>108%num | Entry0=>108%num end.
Definition next_node (l:lane) : VarOrder.T := match l with Address=>3563%num | Entry3=>3567%num | Entry2=>3569%num | Entry1=>3571%num | Entry0=>3573%num end.
Definition drive_body (l:lane) : fexpr VarOrder.T := match l with Address=>(@Eref VarOrder.T (3563%num)) | Entry3=>(@Eref VarOrder.T (3567%num)) | Entry2=>(@Eref VarOrder.T (3569%num)) | Entry1=>(@Eref VarOrder.T (3571%num)) | Entry0=>(@Eref VarOrder.T (3573%num)) end.
Definition decl_position (l:lane) : nat := match l with Address=>61412 | Entry3=>61381 | Entry2=>61380 | Entry1=>61379 | Entry0=>61378 end.
Definition decl_prefix (l:lane) := take (decl_position l) lo_module_0_stmts.
Definition decl_suffix (l:lane) := drop (decl_position l).+1 lo_module_0_stmts.
Definition drive_position (l:lane) : nat := match l with Address=>61586 | Entry3=>61584 | Entry2=>61583 | Entry1=>61582 | Entry0=>61581 end.
Definition drive_prefix (l:lane) := take (drive_position l) lo_module_0_stmts.
Definition drive_suffix (l:lane) := drop (drive_position l).+1 lo_module_0_stmts.
Lemma decl_nth l : nth (@Sskip VarOrder.T) lo_module_0_stmts (decl_position l) =
 @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (reg l) (width l) (clock l)).
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma drive_nth l : nth (@Sskip VarOrder.T) lo_module_0_stmts (drive_position l) =
 @Sfcnct VarOrder.T (reg l) (drive_body l).
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma decl_bound l : decl_position l < size lo_module_0_stmts.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma drive_bound l : drive_position l < size lo_module_0_stmts.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma decl_split l : lo_module_0_stmts = decl_prefix l ++
 @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (reg l) (width l) (clock l)) :: decl_suffix l.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ (decl_bound l)) (decl_nth l). reflexivity. Qed.
Lemma drive_split l : lo_module_0_stmts = drive_prefix l ++
 @Sfcnct VarOrder.T (reg l) (drive_body l) :: drive_suffix l.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ (drive_bound l)) (drive_nth l). reflexivity. Qed.
Lemma reg_member l : reg l \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma decl_before l : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (reg l)) (decl_prefix l) = true.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma decl_after l : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (reg l)) (decl_suffix l) = true.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma drive_after l : all (register_outside (reg l)) (drive_suffix l) = true.
Proof. destruct l; vm_compute; reflexivity. Qed.
Print Assumptions drive_split.
End DUTMemoryRequestPipelineSnapshotBindings.
