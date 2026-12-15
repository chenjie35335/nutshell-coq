From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion.
Module ScoreboardBusyBindings.




Strategy -100 [nut_pending nut_initial_known].
Definition busy_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (8144%num)) (@Econst VarOrder.T (Fuint 32) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (45967%num))).
Definition busy_decl_prefix := take 16253 lo_module_0_stmts.
Definition busy_decl_suffix := drop 16254 lo_module_0_stmts.
Lemma busy_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 16253 = @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (45968%num) 32 (8145%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma busy_decl_bound : 16253 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma busy_decl_split : lo_module_0_stmts = busy_decl_prefix ++ (@Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (45968%num) 32 (8145%num))) :: busy_decl_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ busy_decl_bound) busy_decl_nth. reflexivity. Qed.
Definition busy_drive_prefix := take 16671 lo_module_0_stmts.
Definition busy_drive_suffix := drop 16672 lo_module_0_stmts.
Lemma busy_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 16671 = @Sfcnct VarOrder.T (45968%num) busy_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma busy_drive_bound : 16671 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma busy_drive_split : lo_module_0_stmts = busy_drive_prefix ++ (@Sfcnct VarOrder.T (45968%num) busy_driver_body) :: busy_drive_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ busy_drive_bound) busy_drive_nth. reflexivity. Qed.
Lemma busy_reg_member : (45968%num) \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma busy_decl_before : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (45968%num)) busy_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma busy_decl_after : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (45968%num)) busy_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma busy_drive_after : all (register_outside (45968%num)) busy_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma busy_initial_known : (45968%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Definition control_equation_positions := [::16475;16476;16479;16480;16481;16482;16483;16484;16485;16486;16487;16488;16489;16490;16491;16492].
Definition control_equation_statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_16475;lo_module_0_stmt_16476;lo_module_0_stmt_16479;lo_module_0_stmt_16480;lo_module_0_stmt_16481;lo_module_0_stmt_16482;lo_module_0_stmt_16483;lo_module_0_stmt_16484;lo_module_0_stmt_16485;lo_module_0_stmt_16486;lo_module_0_stmt_16487;lo_module_0_stmt_16488;lo_module_0_stmt_16489;lo_module_0_stmt_16490;lo_module_0_stmt_16491;lo_module_0_stmt_16492].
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
Definition control_frontier : seq (VarOrder.T*fgtyp) := [::(45968%num,Fuint 32)].
Lemma busy_pending_frame : all (firrtl.LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (45968%num)) nut_pending.
Proof.
 apply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (45968%num) Member (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ busy_initial_known)).
Qed.
End ScoreboardBusyBindings.
