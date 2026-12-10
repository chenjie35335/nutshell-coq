From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion X0ConnectionEquations NutCoreValidIfTypeTable.
Module MscratchPrivilegeRegisterBindings.
Strategy -100 [nut_pending nut_initial_known].
Definition privilege_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (41544%num)) (@Econst VarOrder.T (Fuint 2) [::true;true]) (@Eref VarOrder.T (41959%num))).
Definition privilege_decl_prefix := take 19013 lo_module_0_stmts.
Definition privilege_decl_suffix := drop 19014 lo_module_0_stmts.
Lemma privilege_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 19013 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (41960%num) 2 (41545%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma privilege_decl_bound : 19013 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma privilege_decl_split : lo_module_0_stmts = privilege_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (41960%num) 2 (41545%num)))::privilege_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ privilege_decl_bound) privilege_decl_nth. reflexivity. Qed.
Definition privilege_drive_prefix := take 21483 lo_module_0_stmts.
Definition privilege_drive_suffix := drop 21484 lo_module_0_stmts.
Lemma privilege_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 21483 = @Sfcnct VarOrder.T (41960%num) privilege_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma privilege_drive_bound : 21483 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma privilege_drive_split : lo_module_0_stmts = privilege_drive_prefix ++ (@Sfcnct VarOrder.T (41960%num) privilege_driver_body)::privilege_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ privilege_drive_bound) privilege_drive_nth. reflexivity. Qed.
Lemma privilege_is_reg : (41960%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma privilege_initial_known : (41960%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma privilege_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (41960%num)) privilege_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma privilege_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (41960%num)) privilege_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma privilege_drive_after : all (register_outside (41960%num)) privilege_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Definition checked_type := match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with
 | Some table=>TE.find (41960%num) table == Some (Fuint 2) | None=>false end.
Lemma canonical_type : checked_type=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts nut_pending nut_initial_known.
Lemma pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (41960%num)) nut_pending.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (41960%num) Member (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ privilege_initial_known)).
Qed.
Print Assumptions privilege_decl_split.
Print Assumptions privilege_drive_split.
Print Assumptions pending_frame.
End MscratchPrivilegeRegisterBindings.
