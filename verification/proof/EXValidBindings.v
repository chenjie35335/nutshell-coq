From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion.
Module EXValidBindings.




Strategy -100 [nut_pending nut_initial_known].
Definition valid_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (1297%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (7679%num))).
Definition valid_decl_prefix := take 55990 lo_module_0_stmts.
Definition valid_decl_suffix := drop 55991 lo_module_0_stmts.
Lemma valid_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 55990 = @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (7680%num) 1 (1298%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma valid_decl_bound : 55990 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma valid_decl_split : lo_module_0_stmts = valid_decl_prefix ++ (@Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (7680%num) 1 (1298%num))) :: valid_decl_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ valid_decl_bound) valid_decl_nth. reflexivity. Qed.
Definition valid_drive_prefix := take 56723 lo_module_0_stmts.
Definition valid_drive_suffix := drop 56724 lo_module_0_stmts.
Lemma valid_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 56723 = @Sfcnct VarOrder.T (7680%num) valid_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma valid_drive_bound : 56723 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma valid_drive_split : lo_module_0_stmts = valid_drive_prefix ++ (@Sfcnct VarOrder.T (7680%num) valid_driver_body) :: valid_drive_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ valid_drive_bound) valid_drive_nth. reflexivity. Qed.
Lemma valid_reg_member : (7680%num) \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma valid_decl_before : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (7680%num)) valid_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma valid_decl_after : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (7680%num)) valid_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma valid_drive_after : all (register_outside (7680%num)) valid_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma valid_initial_known : (7680%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Definition control_equation_positions := [::55991;55992;55993;55994;55995;56474].
Definition control_equation_statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_55991;lo_module_0_stmt_55992;lo_module_0_stmt_55993;lo_module_0_stmt_55994;lo_module_0_stmt_55995;lo_module_0_stmt_56474].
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
Definition control_frontier : seq (VarOrder.T*fgtyp) := [::(7680%num,Fuint 1);(8009%num,Fuint 1)].
Lemma valid_pending_frame : all (firrtl.LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (7680%num)) nut_pending.
Proof.
 apply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (7680%num) Member (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ valid_initial_known)).
Qed.
Lemma control_initial_types : all (fun kv=>TE.vtyp kv.1 (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)==kv.2) control_frontier=true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_node_frame : all (fun kv=>all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) lo_module_0_stmts) control_frontier=true.
Proof. vm_compute. reflexivity. Qed.
End EXValidBindings.
