From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion.
From NutProof Require NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes TypeFlowCertificates ActualSelectedNodeEquations.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane.
Module FetchSequentialPCBindings.




Strategy -100 [nut_pending nut_initial_known].
Definition pc_driver_body : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (46594%num)) (@Econst VarOrder.T (Fuint 39) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false]) (@Eref VarOrder.T (51582%num))).
Definition pc_decl_prefix := take 9462 lo_module_0_stmts.
Definition pc_decl_suffix := drop 9463 lo_module_0_stmts.
Lemma pc_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 9462 = @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (51583%num) 39 (46595%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma pc_decl_bound : 9462 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma pc_decl_split : lo_module_0_stmts = pc_decl_prefix ++ (@Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (51583%num) 39 (46595%num))) :: pc_decl_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ pc_decl_bound) pc_decl_nth. reflexivity. Qed.
Definition pc_drive_prefix := take 9597 lo_module_0_stmts.
Definition pc_drive_suffix := drop 9598 lo_module_0_stmts.
Lemma pc_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 9597 = @Sfcnct VarOrder.T (51583%num) pc_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma pc_drive_bound : 9597 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma pc_drive_split : lo_module_0_stmts = pc_drive_prefix ++ (@Sfcnct VarOrder.T (51583%num) pc_driver_body) :: pc_drive_suffix.
Proof. rewrite (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ pc_drive_bound) pc_drive_nth. reflexivity. Qed.
Lemma pc_reg_member : (51583%num) \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma pc_decl_before : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (51583%num)) pc_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma pc_decl_after : all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (51583%num)) pc_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma pc_drive_after : all (register_outside (51583%num)) pc_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma pc_initial_known : (51583%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Definition control_equation_positions := [::9463;9464;9465;9466;9467;9468;9469;9470;9482;9483;9484;9485;9493].
Definition control_equation_statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_9463;lo_module_0_stmt_9464;lo_module_0_stmt_9465;lo_module_0_stmt_9466;lo_module_0_stmt_9467;lo_module_0_stmt_9468;lo_module_0_stmt_9469;lo_module_0_stmt_9470;lo_module_0_stmt_9482;lo_module_0_stmt_9483;lo_module_0_stmt_9484;lo_module_0_stmt_9485;lo_module_0_stmt_9493].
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

Lemma pc_pending_frame : all (firrtl.LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (51583%num)) nut_pending.
Proof.
 apply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known (51583%num) Member (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ pc_initial_known)).
Qed.
Definition fields:seq(VarOrder.T*fgtyp):=[::(51583%num,Fuint 39);(51582%num,Fuint 39);(51576%num,Fuint 39);(51637%num,Fuint 39);(51638%num,Fuint 39);(51640%num,Fuint 39);(51639%num,Fuint 39);(51641%num,Fuint 39);(51562%num,Fuint 39);(46586%num,Fuint 39);(51649%num,Fuint 39);(51650%num,Fuint 39);(46584%num,Fuint 1);(46593%num,Fuint 1);(46719%num,Fuint 1);(51626%num,Fuint 1);(51654%num,Fuint 1);(51564%num,Fuint 1);(51635%num,Fuint 1);(51636%num,Fuint 1);(46594%num,Fuint 1)].
Definition frontier:seq(VarOrder.T*fgtyp):=[::(51583%num,Fuint 39);(51641%num,Fuint 39);(51562%num,Fuint 39);(46586%num,Fuint 39);(46584%num,Fuint 1);(46593%num,Fuint 1);(46719%num,Fuint 1);(51564%num,Fuint 1);(51635%num,Fuint 1);(51636%num,Fuint 1);(46594%num,Fuint 1)].
Definition checked_fields:=match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with Some table=>all(fun field=>TE.find field.1 table==Some field.2)frontier|None=>false end.
Lemma canonical_fields:checked_fields=true. Proof. vm_compute. reflexivity. Qed.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Lemma frontier_type {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id typ:
 List.In(id,typ)frontier ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as[table Run].
 have Check:=canonical_fields. unfold checked_fields in Check. rewrite Run in Check.
 have Found:=firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member. move/eqP:Found=>Found.
 exact(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id typ Found).
Qed.
Definition targets39:seq VarOrder.T:=[::51583%num;51582%num;51576%num;51637%num;51638%num;51640%num;51639%num;51641%num;51562%num;46586%num;51649%num;51650%num].
Definition targets1:seq VarOrder.T:=[::46584%num;46593%num;46719%num;51626%num;51654%num;51564%num;51635%num;51636%num;46594%num].
Lemma cert39:TypeFlowCertificates.check_type_targets targets39(Fuint 39)
 (TypeFlowCertificates.propagate_node_types control_equation_statements(TypeFlowCertificates.frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma cert1:TypeFlowCertificates.check_type_targets targets1(Fuint 1)
 (TypeFlowCertificates.propagate_node_types control_equation_statements(TypeFlowCertificates.frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma node_tags:all(fun st=>match st with Snode _ _=>true|_=>false end)control_equation_statements=true.
Proof. reflexivity. Qed.
Lemma field_classification:all(fun field=>((field.2==Fuint 39)&&(field.1 \in targets39))||((field.2==Fuint 1)&&(field.1 \in targets1)))fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma field_type {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id typ:
 List.In(id,typ)fields ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Member.
 have Front:TypeFlowCertificates.frontier_type_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)frontier.
 { apply List.Forall_forall. move=>[key kind]InFront. exact(frontier_type view key kind InFront). }
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view control_equation_statements node_tags control_equation_pending.
 have Equations:=TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)control_equation_statements Facts.
 have Class:=firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ field_classification Member.
 move/orP:Class=>[/andP[/eqP Same Selected]|/andP[/eqP Same Selected]].
 - change(typ=Fuint 39)in Same. subst typ. apply(TypeFlowCertificates.checked_type_targets_sound frontier control_equation_statements targets39(Fuint 39) _ Front Equations cert39 id).
   exact(firrtl.LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ Selected).
 - change(typ=Fuint 1)in Same. subst typ. apply(TypeFlowCertificates.checked_type_targets_sound frontier control_equation_statements targets1(Fuint 1) _ Front Equations cert1 id).
   exact(firrtl.LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ Selected).
Qed.
End FetchSequentialPCBindings.
