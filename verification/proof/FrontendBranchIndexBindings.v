From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion ActualFlatEdgeView ActualRegisterLane.
Module FrontendBranchIndexBindings.




Strategy -100 [nut_pending nut_initial_known].
Definition pc_driver_body : fexpr VarOrder.T := (@Eref VarOrder.T (46243%num)).
Definition pc_decl_prefix := take 14900 lo_module_0_stmts.
Definition pc_decl_suffix := drop 14901 lo_module_0_stmts.
Lemma pc_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 14900 = @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (46244%num) 4 (1344%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma pc_decl_bound : 14900 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma pc_decl_split : lo_module_0_stmts = pc_decl_prefix ++ (@Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (46244%num) 4 (1344%num))) :: pc_decl_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ pc_decl_bound) pc_decl_nth. reflexivity. Qed.
Definition pc_drive_prefix := take 15803 lo_module_0_stmts.
Definition pc_drive_suffix := drop 15804 lo_module_0_stmts.
Lemma pc_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 15803 = @Sfcnct VarOrder.T (46244%num) pc_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma pc_drive_bound : 15803 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma pc_drive_split : lo_module_0_stmts = pc_drive_prefix ++ (@Sfcnct VarOrder.T (46244%num) pc_driver_body) :: pc_drive_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ pc_drive_bound) pc_drive_nth. reflexivity. Qed.
Lemma pc_reg_member : (46244%num) \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma pc_decl_before : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (46244%num)) pc_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma pc_decl_after : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (46244%num)) pc_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma pc_drive_after : all (register_outside (46244%num)) pc_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma pc_initial_known : (46244%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Definition control_equation_positions := [::14939].
Definition control_equation_statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_14939].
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
Definition control_frontier : seq (VarOrder.T*fgtyp) := [::(46244%num,Fuint 4);(47219%num,Fuint 4)].
Lemma pc_pending_frame : all (firrtl.LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (46244%num)) nut_pending.
Proof.
 apply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (46244%num) Member (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ pc_initial_known)).
Qed.
Definition typed_fields : seq (VarOrder.T*fgtyp) :=
 [::(46244%num,Fuint 4);(47219%num,Fuint 4);(46449%num,Fuint 4);
 (48356%num,Fuint 4);(48470%num,Fuint 4);(46676%num,Fuint 4);(3354%num,Fuint 4)].
Lemma initial_types : all OX_T.wire_initial_check typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames : all (fun kv=>all (OX_X.type_node_outside kv.1) lo_module_0_stmts) typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma field_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier typ :
 List.In(identifier,typ)typed_fields -> TE.vtyp identifier(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Member.
 have Initial:=OX_N.all_list_member _ _ _ _ initial_types Member.
 have Outside:=OX_N.all_list_member _ _ _ _ type_frames Member.
 cbn[OX_T.wire_initial_check]in Initial. move/eqP:Initial=>Initial.
 exact(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view identifier typ Initial Outside).
Qed.
Definition route_positions := [::10014;15675;13472;11749;13358;15491].
Definition route_statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_10014;lo_module_0_stmt_15675;lo_module_0_stmt_13472;lo_module_0_stmt_11749;lo_module_0_stmt_13358;lo_module_0_stmt_15491].
Lemma route_slice : map(nth(@Sskip VarOrder.T)lo_module_0_stmts)route_positions=route_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma route_bounds : all(fun n=>n<size lo_module_0_stmts)route_positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma route_filters : all x0_pending_filter route_statements=true.
Proof. vm_compute. reflexivity. Qed.
Lemma route_pending st : List.In st route_statements ->List.In st(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>Member. unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - rewrite -route_slice in Member. apply List.in_map_iff in Member as[index[Equal Member]]. subst st.
   apply nth_list_member. exact(firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ route_bounds Member).
 - exact(firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ route_filters Member).
Qed.
Print Assumptions field_type.
Print Assumptions route_pending.
End FrontendBranchIndexBindings.
