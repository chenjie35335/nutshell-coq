From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion.
Module WBUControlBindings.




Strategy -100 [nut_pending nut_initial_known].
Definition fu_driver_body : fexpr VarOrder.T := (@Eref VarOrder.T (7483%num)).
Definition fu_decl_prefix := take 56154 lo_module_0_stmts.
Definition fu_decl_suffix := drop 56155 lo_module_0_stmts.
Lemma fu_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 56154 = @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (7484%num) 3 (1298%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma fu_decl_bound : 56154 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma fu_decl_split : lo_module_0_stmts = fu_decl_prefix ++ (@Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (7484%num) 3 (1298%num))) :: fu_decl_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ fu_decl_bound) fu_decl_nth. reflexivity. Qed.
Definition fu_drive_prefix := take 56821 lo_module_0_stmts.
Definition fu_drive_suffix := drop 56822 lo_module_0_stmts.
Lemma fu_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 56821 = @Sfcnct VarOrder.T (7484%num) fu_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma fu_drive_bound : 56821 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma fu_drive_split : lo_module_0_stmts = fu_drive_prefix ++ (@Sfcnct VarOrder.T (7484%num) fu_driver_body) :: fu_drive_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ fu_drive_bound) fu_drive_nth. reflexivity. Qed.
Lemma fu_reg_member : (7484%num) \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma fu_decl_before : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (7484%num)) fu_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fu_decl_after : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (7484%num)) fu_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fu_drive_after : all (register_outside (7484%num)) fu_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fu_initial_known : (7484%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Definition dest_driver_body : fexpr VarOrder.T := (@Eref VarOrder.T (7473%num)).
Definition dest_decl_prefix := take 56159 lo_module_0_stmts.
Definition dest_decl_suffix := drop 56160 lo_module_0_stmts.
Lemma dest_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 56159 = @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (7474%num) 5 (1298%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma dest_decl_bound : 56159 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma dest_decl_split : lo_module_0_stmts = dest_decl_prefix ++ (@Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (7474%num) 5 (1298%num))) :: dest_decl_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ dest_decl_bound) dest_decl_nth. reflexivity. Qed.
Definition dest_drive_prefix := take 56826 lo_module_0_stmts.
Definition dest_drive_suffix := drop 56827 lo_module_0_stmts.
Lemma dest_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 56826 = @Sfcnct VarOrder.T (7474%num) dest_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma dest_drive_bound : 56826 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma dest_drive_split : lo_module_0_stmts = dest_drive_prefix ++ (@Sfcnct VarOrder.T (7474%num) dest_driver_body) :: dest_drive_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ dest_drive_bound) dest_drive_nth. reflexivity. Qed.
Lemma dest_reg_member : (7474%num) \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma dest_decl_before : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (7474%num)) dest_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dest_decl_after : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (7474%num)) dest_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dest_drive_after : all (register_outside (7474%num)) dest_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dest_initial_known : (7474%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Definition wen_driver_body : fexpr VarOrder.T := (@Eref VarOrder.T (7475%num)).
Definition wen_decl_prefix := take 56158 lo_module_0_stmts.
Definition wen_decl_suffix := drop 56159 lo_module_0_stmts.
Lemma wen_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 56158 = @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (7476%num) 1 (1298%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma wen_decl_bound : 56158 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma wen_decl_split : lo_module_0_stmts = wen_decl_prefix ++ (@Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (7476%num) 1 (1298%num))) :: wen_decl_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ wen_decl_bound) wen_decl_nth. reflexivity. Qed.
Definition wen_drive_prefix := take 56825 lo_module_0_stmts.
Definition wen_drive_suffix := drop 56826 lo_module_0_stmts.
Lemma wen_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 56825 = @Sfcnct VarOrder.T (7476%num) wen_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma wen_drive_bound : 56825 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma wen_drive_split : lo_module_0_stmts = wen_drive_prefix ++ (@Sfcnct VarOrder.T (7476%num) wen_driver_body) :: wen_drive_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ wen_drive_bound) wen_drive_nth. reflexivity. Qed.
Lemma wen_reg_member : (7476%num) \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma wen_decl_before : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (7476%num)) wen_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma wen_decl_after : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (7476%num)) wen_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma wen_drive_after : all (register_outside (7476%num)) wen_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma wen_initial_known : (7476%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Definition valid_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (1297%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (7567%num))).
Definition valid_decl_prefix := take 56107 lo_module_0_stmts.
Definition valid_decl_suffix := drop 56108 lo_module_0_stmts.
Lemma valid_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 56107 = @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (7568%num) 1 (1298%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma valid_decl_bound : 56107 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma valid_decl_split : lo_module_0_stmts = valid_decl_prefix ++ (@Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (7568%num) 1 (1298%num))) :: valid_decl_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ valid_decl_bound) valid_decl_nth. reflexivity. Qed.
Definition valid_drive_prefix := take 56779 lo_module_0_stmts.
Definition valid_drive_suffix := drop 56780 lo_module_0_stmts.
Lemma valid_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 56779 = @Sfcnct VarOrder.T (7568%num) valid_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma valid_drive_bound : 56779 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma valid_drive_split : lo_module_0_stmts = valid_drive_prefix ++ (@Sfcnct VarOrder.T (7568%num) valid_driver_body) :: valid_drive_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ valid_drive_bound) valid_drive_nth. reflexivity. Qed.
Lemma valid_reg_member : (7568%num) \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma valid_decl_before : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (7568%num)) valid_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma valid_decl_after : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (7568%num)) valid_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma valid_drive_after : all (register_outside (7568%num)) valid_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma valid_initial_known : (7568%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Definition control_equation_positions := [::21801;21806;21805;56597;56602;55865;56464;56601;55864;56463;56555;56216;56221;56220;56108;56109;56110;56111;56112;55733].
Definition control_equation_statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_21801;lo_module_0_stmt_21806;lo_module_0_stmt_21805;lo_module_0_stmt_56597;lo_module_0_stmt_56602;lo_module_0_stmt_55865;lo_module_0_stmt_56464;lo_module_0_stmt_56601;lo_module_0_stmt_55864;lo_module_0_stmt_56463;lo_module_0_stmt_56555;lo_module_0_stmt_56216;lo_module_0_stmt_56221;lo_module_0_stmt_56220;lo_module_0_stmt_56108;lo_module_0_stmt_56109;lo_module_0_stmt_56110;lo_module_0_stmt_56111;lo_module_0_stmt_56112;lo_module_0_stmt_55733].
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
Definition control_frontier : seq (VarOrder.T*fgtyp) := [::(7484%num,Fuint 3);(7474%num,Fuint 5);(7476%num,Fuint 1);(7568%num,Fuint 1);(8276%num,Fuint 3);(8271%num,Fuint 5);(8272%num,Fuint 1);(7879%num,Fuint 3);(7874%num,Fuint 5);(8026%num,Fuint 5);(8027%num,Fuint 5);(7875%num,Fuint 1);(8028%num,Fuint 1);(8029%num,Fuint 1);(7921%num,Fuint 1)].
Lemma control_initial_types : all (fun kv => TE.vtyp kv.1 (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) == kv.2) control_frontier = true.
Proof. vm_compute. reflexivity. Qed.
Definition node_outside identifier (st:firrtl.LoCircuit.LoCircuit.stmt) := match st with Snode sink _ => identifier != sink | _ => true end.
Lemma control_node_frame : all (fun kv => all (node_outside kv.1) lo_module_0_stmts) control_frontier = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fu_pending_frame : all (firrtl.LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (7484%num)) nut_pending.
Proof.
 apply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (7484%num) Member (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ fu_initial_known)).
Qed.
Lemma dest_pending_frame : all (firrtl.LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (7474%num)) nut_pending.
Proof.
 apply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (7474%num) Member (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ dest_initial_known)).
Qed.
Lemma wen_pending_frame : all (firrtl.LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (7476%num)) nut_pending.
Proof.
 apply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (7476%num) Member (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ wen_initial_known)).
Qed.
Lemma valid_pending_frame : all (firrtl.LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (7568%num)) nut_pending.
Proof.
 apply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (7568%num) Member (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ valid_initial_known)).
Qed.
End WBUControlBindings.
