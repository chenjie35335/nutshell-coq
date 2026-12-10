From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion.
Module WBRedirectBindings.
Strategy -100 [nut_pending nut_initial_known].
Definition redirect_driver_body : fexpr VarOrder.T := (@Eref VarOrder.T (7555%num)).
Definition redirect_decl_prefix := take 56118 lo_module_0_stmts.
Definition redirect_decl_suffix := drop 56119 lo_module_0_stmts.
Lemma redirect_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 56118 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (7556%num) 1 (1298%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma redirect_decl_bound : 56118 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma redirect_decl_split : lo_module_0_stmts = redirect_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (7556%num) 1 (1298%num))) :: redirect_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ redirect_decl_bound) redirect_decl_nth. reflexivity. Qed.
Definition redirect_drive_prefix := take 56785 lo_module_0_stmts.
Definition redirect_drive_suffix := drop 56786 lo_module_0_stmts.
Lemma redirect_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 56785 = @Sfcnct VarOrder.T (7556%num) redirect_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma redirect_drive_bound : 56785 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma redirect_drive_split : lo_module_0_stmts = redirect_drive_prefix ++ (@Sfcnct VarOrder.T (7556%num) redirect_driver_body) :: redirect_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ redirect_drive_bound) redirect_drive_nth. reflexivity. Qed.
Lemma redirect_reg_member : (7556%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma redirect_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (7556%num)) redirect_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma redirect_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (7556%num)) redirect_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma redirect_drive_after : all (register_outside (7556%num)) redirect_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma redirect_initial_known : (7556%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Definition control_frontier : seq(VarOrder.T*fgtyp) := [::(7556%num,Fuint 1);(8312%num,Fuint 1);(7915%num,Fuint 1)].
Lemma control_initial_types : all(fun kv=>TE.vtyp kv.1(LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)==kv.2)control_frontier=true.
Proof. vm_compute. reflexivity. Qed.
Definition node_outside id(st:LoCircuit.LoCircuit.stmt):=match st with Snode sink _=>id!=sink|_=>true end.
Lemma control_node_frame : all(fun kv=>all(node_outside kv.1)lo_module_0_stmts)control_frontier=true.
Proof. vm_compute. reflexivity. Qed.
Lemma redirect_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (7556%num)) nut_pending.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (7556%num) Member (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ redirect_initial_known)).
Qed.
Definition control_equation_positions := [::21765;56180;56561].
Definition control_equation_statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_21765;lo_module_0_stmt_56180;lo_module_0_stmt_56561].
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
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.


Print Assumptions redirect_pending_frame.
End WBRedirectBindings.
