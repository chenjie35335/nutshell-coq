From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion.
Module FetchUserRelayBindings.
Strategy -100 [nut_pending nut_initial_known].
Definition data_driver_body : fexpr VarOrder.T := (@Eref VarOrder.T (5696%num)).
Definition data_decl_prefix := take 58881 lo_module_0_stmts.
Definition data_decl_suffix := drop 58882 lo_module_0_stmts.
Lemma data_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 58881 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5697%num) 87 (206%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma data_decl_bound : 58881 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma data_decl_split : lo_module_0_stmts = data_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (5697%num) 87 (206%num))) :: data_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ data_decl_bound) data_decl_nth. reflexivity. Qed.
Definition data_drive_prefix := take 59039 lo_module_0_stmts.
Definition data_drive_suffix := drop 59040 lo_module_0_stmts.
Lemma data_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 59039 = @Sfcnct VarOrder.T (5697%num) data_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma data_drive_bound : 59039 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma data_drive_split : lo_module_0_stmts = data_drive_prefix ++ (@Sfcnct VarOrder.T (5697%num) data_driver_body) :: data_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ data_drive_bound) data_drive_nth. reflexivity. Qed.
Lemma data_reg_member : (5697%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma data_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (5697%num)) data_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma data_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (5697%num)) data_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma data_drive_after : all (register_outside (5697%num)) data_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions data_drive_split.

From NutProof Require Import ActualRegisterLane ActualFlatEdgeView ReferenceAddPathTypeMembers.
Definition typed_fields : seq (VarOrder.T * fgtyp) := [::(192%num,Fuint 87);(5697%num,Fuint 87)].
Lemma initial_types : all X0TypeEnvironment.X0TypeEnvironment.wire_initial_check typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames : all (fun kv=>all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) lo_module_0_stmts) typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma field_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier typ :
 List.In (identifier,typ) typed_fields ->
 TE.vtyp identifier (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=> Member.
 have Initial:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types Member.
 have Outside:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_frames Member.
 cbn [X0TypeEnvironment.X0TypeEnvironment.wire_initial_check] in Initial. move/eqP:Initial=>Initial.
 exact (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view identifier typ Initial Outside).
Qed.
Print Assumptions field_type.
Definition control_equation_positions := [::58887].
Definition control_equation_statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_58887].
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
Print Assumptions control_equation_pending.
End FetchUserRelayBindings.
