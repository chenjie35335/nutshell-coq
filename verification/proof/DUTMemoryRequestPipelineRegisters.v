From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic OriginalX0Assertion
 LoRFRegisterFacts TLBRegisterProjection.
Module DUTMemoryRequestPipelineRegisters.


Strategy -100 [nut_pending nut_initial_known].
Inductive lane := LoadFault | StoreFault | WalkState | NeedFlush | AlreadyOut.
Definition reg (l:lane) : VarOrder.T := match l with LoadFault=>4302%num | StoreFault=>4300%num | WalkState=>4298%num | NeedFlush=>4286%num | AlreadyOut=>4288%num end.
Definition width (l:lane) : nat := match l with LoadFault=>1 | StoreFault=>1 | WalkState=>3 | NeedFlush=>1 | AlreadyOut=>1 end.
Definition clock (l:lane) : VarOrder.T := match l with LoadFault=>3624%num | StoreFault=>3624%num | WalkState=>3624%num | NeedFlush=>3624%num | AlreadyOut=>3624%num end.
Definition next_node (l:lane) : VarOrder.T := match l with LoadFault=>4301%num | StoreFault=>4299%num | WalkState=>4297%num | NeedFlush=>4285%num | AlreadyOut=>4287%num end.
Definition drive_body (l:lane) : fexpr VarOrder.T := match l with LoadFault=>(@Emux VarOrder.T (@Eref VarOrder.T (3623%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (4301%num))) | StoreFault=>(@Emux VarOrder.T (@Eref VarOrder.T (3623%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (4299%num))) | WalkState=>(@Emux VarOrder.T (@Eref VarOrder.T (3623%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (4297%num))) | NeedFlush=>(@Emux VarOrder.T (@Eref VarOrder.T (3623%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (4285%num))) | AlreadyOut=>(@Emux VarOrder.T (@Eref VarOrder.T (3623%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (4287%num))) end.
Definition decl_position (l:lane) : nat := match l with LoadFault=>59892 | StoreFault=>59893 | WalkState=>59703 | NeedFlush=>59737 | AlreadyOut=>59901 end.
Definition decl_prefix (l:lane) := take (decl_position l) lo_module_0_stmts.
Definition decl_suffix (l:lane) := drop (decl_position l).+1 lo_module_0_stmts.
Definition drive_position (l:lane) : nat := match l with LoadFault=>60756 | StoreFault=>60757 | WalkState=>60758 | NeedFlush=>60764 | AlreadyOut=>60763 end.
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
End DUTMemoryRequestPipelineRegisters.
