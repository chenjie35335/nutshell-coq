From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion.
Module ReferenceX0Bindings.
Strategy -100 [nut_pending nut_initial_known].
Definition declaration_prefix := take 54144 lo_module_0_stmts.
Definition declaration_suffix := drop 54145 lo_module_0_stmts.
Lemma declaration_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 54144 = (@Sreg VarOrder.T (@mk_freg VarOrder.T (9763%num) (Fuint 64) (8903%num) (@Rst VarOrder.T (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (9763%num))))).
Proof. vm_compute. reflexivity. Qed.
Lemma declaration_bound : 54144 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration_split : lo_module_0_stmts = declaration_prefix ++ ((@Sreg VarOrder.T (@mk_freg VarOrder.T (9763%num) (Fuint 64) (8903%num) (@Rst VarOrder.T (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (9763%num))))))::declaration_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ declaration_bound) declaration_nth. reflexivity. Qed.
Definition drive_prefix := take 54529 lo_module_0_stmts.
Definition drive_suffix := drop 54530 lo_module_0_stmts.
Lemma drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 54529 = (@Sfcnct VarOrder.T (9763%num) (@Emux VarOrder.T (@Eref VarOrder.T (8902%num)) (@Eref VarOrder.T (9915%num)) (@Eref VarOrder.T (9914%num)))).
Proof. vm_compute. reflexivity. Qed.
Lemma drive_bound : 54529 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma drive_split : lo_module_0_stmts = drive_prefix ++ ((@Sfcnct VarOrder.T (9763%num) (@Emux VarOrder.T (@Eref VarOrder.T (8902%num)) (@Eref VarOrder.T (9915%num)) (@Eref VarOrder.T (9914%num)))))::drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ drive_bound) drive_nth. reflexivity. Qed.
Lemma is_register : (9763%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_known : (9763%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (9763%num)) declaration_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (9763%num)) declaration_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma drive_after : all (register_outside (9763%num)) drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
End ReferenceX0Bindings.
