From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion.
Module ReferenceRFStateBindings.
Strategy -100 [nut_pending nut_initial_known].
Definition x2_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (8902%num)) (@Eref VarOrder.T (9911%num)) (@Eref VarOrder.T (9910%num))).
Definition x2_decl_prefix := take 54146 lo_module_0_stmts.
Definition x2_decl_suffix := drop 54147 lo_module_0_stmts.
Lemma x2_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 54146 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (9759%num) 64 (8903%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma x2_decl_bound : 54146 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma x2_decl_split : lo_module_0_stmts = x2_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (9759%num) 64 (8903%num)))::x2_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ x2_decl_bound) x2_decl_nth. reflexivity. Qed.
Definition x2_drive_prefix := take 54531 lo_module_0_stmts.
Definition x2_drive_suffix := drop 54532 lo_module_0_stmts.
Lemma x2_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 54531 = @Sfcnct VarOrder.T (9759%num) x2_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma x2_drive_bound : 54531 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma x2_drive_split : lo_module_0_stmts = x2_drive_prefix ++ (@Sfcnct VarOrder.T (9759%num) x2_driver_body)::x2_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ x2_drive_bound) x2_drive_nth. reflexivity. Qed.
Lemma x2_is_reg : (9759%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma x2_no_earlier_decl : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (9759%num)) x2_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma x2_no_later_decl : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (9759%num)) x2_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma x2_no_later_drive : all (register_outside (9759%num)) x2_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma x2_initial_known : (9759%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma x2_zero_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 54216 = @Snode VarOrder.T (9911%num) (@Econst VarOrder.T (Fuint 64) (nseq 64 false)).
Proof. vm_compute. reflexivity. Qed.
Lemma x2_zero_bound : 54216 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Definition x3_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (8902%num)) (@Eref VarOrder.T (9909%num)) (@Eref VarOrder.T (9908%num))).
Definition x3_decl_prefix := take 54147 lo_module_0_stmts.
Definition x3_decl_suffix := drop 54148 lo_module_0_stmts.
Lemma x3_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 54147 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (9757%num) 64 (8903%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma x3_decl_bound : 54147 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma x3_decl_split : lo_module_0_stmts = x3_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (9757%num) 64 (8903%num)))::x3_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ x3_decl_bound) x3_decl_nth. reflexivity. Qed.
Definition x3_drive_prefix := take 54532 lo_module_0_stmts.
Definition x3_drive_suffix := drop 54533 lo_module_0_stmts.
Lemma x3_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 54532 = @Sfcnct VarOrder.T (9757%num) x3_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma x3_drive_bound : 54532 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma x3_drive_split : lo_module_0_stmts = x3_drive_prefix ++ (@Sfcnct VarOrder.T (9757%num) x3_driver_body)::x3_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ x3_drive_bound) x3_drive_nth. reflexivity. Qed.
Lemma x3_is_reg : (9757%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma x3_no_earlier_decl : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (9757%num)) x3_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma x3_no_later_decl : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (9757%num)) x3_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma x3_no_later_drive : all (register_outside (9757%num)) x3_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma x3_initial_known : (9757%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma x3_zero_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 54217 = @Snode VarOrder.T (9909%num) (@Econst VarOrder.T (Fuint 64) (nseq 64 false)).
Proof. vm_compute. reflexivity. Qed.
Lemma x3_zero_bound : 54217 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids.
Lemma x2_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (9759%num)) nut_pending.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (9759%num) Member (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ x2_initial_known)).
Qed.
Lemma x3_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (9757%num)) nut_pending.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (9757%num) Member (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ x3_initial_known)).
Qed.
Definition reference_rf_frontier : seq (VarOrder.T*fgtyp) := [::(9910%num,Fuint 64);(9908%num,Fuint 64)].
Lemma reference_rf_initial_types : all (fun field => TE.vtyp field.1 (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) == field.2) reference_rf_frontier = true.
Proof. vm_compute. reflexivity. Qed.
Definition node_outside id (statement:LoCircuit.LoCircuit.stmt) := match statement with Snode sink _ => id != sink | _ => true end.
Lemma reference_rf_type_frames : all (fun field => all (node_outside field.1) lo_module_0_stmts) reference_rf_frontier = true.
Proof. vm_compute. reflexivity. Qed.
End ReferenceRFStateBindings.
