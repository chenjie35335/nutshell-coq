From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion.
Module DUTQueueTailBindings.




Strategy -100 [nut_pending nut_initial_known].
Definition tail_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (2%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]) (@Eref VarOrder.T (311%num))).
Definition tail_decl_prefix := take 62047 lo_module_0_stmts.
Definition tail_decl_suffix := drop 62048 lo_module_0_stmts.
Lemma tail_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 62047 = @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (312%num) 2 (60%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma tail_decl_bound : 62047 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma tail_decl_split : lo_module_0_stmts = tail_decl_prefix ++ (@Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (312%num) 2 (60%num))) :: tail_decl_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ tail_decl_bound) tail_decl_nth. reflexivity. Qed.
Definition tail_drive_prefix := take 64942 lo_module_0_stmts.
Definition tail_drive_suffix := drop 64943 lo_module_0_stmts.
Lemma tail_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 64942 = @Sfcnct VarOrder.T (312%num) tail_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma tail_drive_bound : 64942 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma tail_drive_split : lo_module_0_stmts = tail_drive_prefix ++ (@Sfcnct VarOrder.T (312%num) tail_driver_body) :: tail_drive_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ tail_drive_bound) tail_drive_nth. reflexivity. Qed.
Lemma tail_reg_member : (312%num) \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma tail_decl_before : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (312%num)) tail_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma tail_decl_after : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (312%num)) tail_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma tail_drive_after : all (register_outside (312%num)) tail_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma tail_initial_known : (312%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma tail_pending_frame : all (firrtl.LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (312%num)) nut_pending.
Proof.
 apply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (312%num) Member (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ tail_initial_known)).
Qed.
End DUTQueueTailBindings.
