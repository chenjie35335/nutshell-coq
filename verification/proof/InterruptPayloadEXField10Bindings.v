(* Metadata bundle: fields0..11 are real intrVec11..0; fields12..15 retain exceptionVec3..0 as unused spare lanes. Transport uses the original SAME queue origin/EXFunctionHistory, never a new alignment map. *)
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion.
Module InterruptPayloadEXField10Bindings.
Strategy -100 [nut_pending nut_initial_known].
Definition immediate_driver_body : fexpr VarOrder.T := (@Eref VarOrder.T (7631%num)).
Definition immediate_decl_prefix := take 56019 lo_module_0_stmts.
Definition immediate_decl_suffix := drop 56020 lo_module_0_stmts.
Lemma immediate_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 56019 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (7632%num) 1 (1298%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma immediate_decl_bound : 56019 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma immediate_decl_split : lo_module_0_stmts = immediate_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (7632%num) 1 (1298%num))) :: immediate_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ immediate_decl_bound) immediate_decl_nth. reflexivity. Qed.
Definition immediate_drive_prefix := take 56747 lo_module_0_stmts.
Definition immediate_drive_suffix := drop 56748 lo_module_0_stmts.
Lemma immediate_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 56747 = @Sfcnct VarOrder.T (7632%num) immediate_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma immediate_drive_bound : 56747 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma immediate_drive_split : lo_module_0_stmts = immediate_drive_prefix ++ (@Sfcnct VarOrder.T (7632%num) immediate_driver_body) :: immediate_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ immediate_drive_bound) immediate_drive_nth. reflexivity. Qed.
Lemma immediate_reg_member : (7632%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma immediate_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (7632%num)) immediate_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma immediate_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (7632%num)) immediate_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma immediate_drive_after : all (register_outside (7632%num)) immediate_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma immediate_initial_known : (7632%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Definition control_equation_positions := [::56074].
Definition control_equation_statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_56074].
Lemma control_equation_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) control_equation_positions = control_equation_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_bounds : all (fun n => n < size lo_module_0_stmts) control_equation_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_filter : all (fun st => match st with
 | Sskip | Swire _ _ | Sreg _ => false | Sfcnct v _ | Sinvalid v => ~~(v \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end) control_equation_statements = true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_member st : List.In st control_equation_statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -control_equation_slice. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ control_equation_bounds Member).
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma control_equation_pending st : List.In st control_equation_statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact (control_equation_member _ Member).
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ control_equation_filter Member).
Qed.
Lemma immediate_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (7632%num)) nut_pending.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (7632%num) Member (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ immediate_initial_known)).
Qed.
End InterruptPayloadEXField10Bindings.
