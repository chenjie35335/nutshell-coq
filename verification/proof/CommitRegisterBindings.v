From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion.
Module CommitRegisterBindings.




Strategy -100 [nut_pending nut_initial_known].
Definition commit_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (7922%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (7921%num))).
Definition commit_decl_prefix := take 55749 lo_module_0_stmts.
Definition commit_decl_suffix := drop 55750 lo_module_0_stmts.
Lemma commit_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 55749 = @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (8388%num) 1 (7923%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma commit_decl_bound : 55749 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma commit_decl_split : lo_module_0_stmts = commit_decl_prefix ++ (@Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (8388%num) 1 (7923%num))) :: commit_decl_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ commit_decl_bound) commit_decl_nth. reflexivity. Qed.
Definition commit_drive_prefix := take 55985 lo_module_0_stmts.
Definition commit_drive_suffix := drop 55986 lo_module_0_stmts.
Lemma commit_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 55985 = @Sfcnct VarOrder.T (8388%num) commit_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma commit_drive_bound : 55985 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma commit_drive_split : lo_module_0_stmts = commit_drive_prefix ++ (@Sfcnct VarOrder.T (8388%num) commit_driver_body) :: commit_drive_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ commit_drive_bound) commit_drive_nth. reflexivity. Qed.
Lemma commit_reg_member : (8388%num) \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma commit_decl_before : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (8388%num)) commit_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma commit_decl_after : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (8388%num)) commit_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma commit_drive_after : all (register_outside (8388%num)) commit_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma commit_initial_known : (8388%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Definition control_equation_positions : seq nat := [::].
Definition control_equation_statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::].
Lemma control_equation_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) control_equation_positions = control_equation_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_bounds : all (fun n => n < size lo_module_0_stmts) control_equation_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_filter : all (fun st => match st with
 | Sskip | Swire _ _ | Sreg _ => false | Sfcnct v _ | Sinvalid v => ~~(v \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end) control_equation_statements = true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_member st : List.In st control_equation_statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -control_equation_slice. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ control_equation_bounds Member).
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids.
Lemma control_equation_pending st : List.In st control_equation_statements -> List.In st (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact (control_equation_member _ Member).
 exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ control_equation_filter Member).
Qed.
Definition control_frontier : seq (VarOrder.T*fgtyp) := [::(8388%num,Fuint 1);(7921%num,Fuint 1);(7922%num,Fuint 1)].
Lemma commit_pending_frame : all (firrtl.LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (8388%num)) nut_pending.
Proof.
 apply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (8388%num) Member (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ commit_initial_known)).
Qed.
End CommitRegisterBindings.
