From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic OriginalX0Assertion
 LoRFRegisterFacts TLBRegisterProjection.
Module MemoryQueueStateBindings.


Strategy -100 [nut_pending nut_initial_known].
Inductive lane := LoadEnq | LoadDeq | LoadFull | StoreEnq | StoreDeq | StoreFull.
Definition reg (l:lane) : VarOrder.T := match l with
| LoadEnq => 9309%num | LoadDeq => 9307%num | LoadFull => 9305%num
| StoreEnq => 9226%num | StoreDeq => 9224%num | StoreFull => 9222%num end.
Definition clock (l:lane) : VarOrder.T := match l with
| LoadEnq | LoadDeq | LoadFull => 9296%num | _ => 9213%num end.
Definition reset (l:lane) : VarOrder.T := match l with
| LoadEnq | LoadDeq | LoadFull => 9295%num | _ => 9212%num end.
Definition next_node (l:lane) : VarOrder.T := match l with
| LoadEnq => 9308%num | LoadDeq => 9306%num | LoadFull => 9304%num
| StoreEnq => 9225%num | StoreDeq => 9223%num | StoreFull => 9221%num end.
Definition drive_body (l:lane) := @Emux VarOrder.T (@Eref VarOrder.T (reset l))
 (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T (next_node l)).
Definition decl_position (l:lane) : nat := match l with
| LoadEnq => 55041 | LoadDeq => 55042 | LoadFull => 55043
| StoreEnq => 55152 | StoreDeq => 55153 | StoreFull => 55154 end.
Definition decl_prefix (l:lane) := take (decl_position l) lo_module_0_stmts.
Definition decl_suffix (l:lane) := drop (decl_position l).+1 lo_module_0_stmts.
Definition drive_position (l:lane) : nat := match l with
| LoadEnq => 55109 | LoadDeq => 55110 | LoadFull => 55111
| StoreEnq => 55220 | StoreDeq => 55221 | StoreFull => 55222 end.
Definition drive_prefix (l:lane) := take (drive_position l) lo_module_0_stmts.
Definition drive_suffix (l:lane) := drop (drive_position l).+1 lo_module_0_stmts.
Lemma decl_nth l : nth (@Sskip VarOrder.T) lo_module_0_stmts (decl_position l) =
 @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (reg l) 1 (clock l)).
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma drive_nth l : nth (@Sskip VarOrder.T) lo_module_0_stmts (drive_position l) =
 @Sfcnct VarOrder.T (reg l) (drive_body l).
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma decl_bound l : decl_position l < size lo_module_0_stmts.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma drive_bound l : drive_position l < size lo_module_0_stmts.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma decl_split l : lo_module_0_stmts = decl_prefix l ++
 @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (reg l) 1 (clock l)) :: decl_suffix l.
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
End MemoryQueueStateBindings.
