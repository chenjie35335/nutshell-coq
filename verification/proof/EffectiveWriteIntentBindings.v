From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
  NutCoreSegmentCertificates FastLoSegments ReferenceAddPathTypeMembers
 TypeFlowCertificates X0ConnectionEquations OriginalX0Assertion
 ParameterizedRFTransitionCone DUTAddWenFlow.
Module EffectiveWriteIntentBindings.




Definition control_equation_positions := [::21662;21663;21664;21665;21666;21667;21635;21636;21637;21638;21668;21669;21670;21671;21643;21644;21645;21646;21672;21673;21674;21675;55733;55864;56463;56520;56601;56555].
Definition control_equation_statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_21662;lo_module_0_stmt_21663;lo_module_0_stmt_21664;lo_module_0_stmt_21665;lo_module_0_stmt_21666;lo_module_0_stmt_21667;lo_module_0_stmt_21635;lo_module_0_stmt_21636;lo_module_0_stmt_21637;lo_module_0_stmt_21638;lo_module_0_stmt_21668;lo_module_0_stmt_21669;lo_module_0_stmt_21670;lo_module_0_stmt_21671;lo_module_0_stmt_21643;lo_module_0_stmt_21644;lo_module_0_stmt_21645;lo_module_0_stmt_21646;lo_module_0_stmt_21672;lo_module_0_stmt_21673;lo_module_0_stmt_21674;lo_module_0_stmt_21675;lo_module_0_stmt_55733;lo_module_0_stmt_55864;lo_module_0_stmt_56463;lo_module_0_stmt_56520;lo_module_0_stmt_56601;lo_module_0_stmt_56555].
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




Definition fields : seq (VarOrder.T * fgtyp) := [::
 (7951%num,Fuint 1);(7963%num,Fuint 1);(7967%num,Fuint 3);(8009%num,Fuint 1);
 (41523%num,Fuint 1);(41526%num,Fuint 1);(41787%num,Fuint 1);(41798%num,Fuint 1)].
Local Transparent lo_module_0_stmts.
Lemma initial_types : all (fun f:VarOrder.T*fgtyp =>
 TE.vtyp f.1 (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations) == f.2) fields = true.
Proof. vm_compute. reflexivity. Qed.
Lemma field_frames : all (fun st => all (fun f:VarOrder.T*fgtyp =>
 X0ConnectionEquations.X0ConnectionEquations.type_node_outside f.1 st) fields) lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Definition targets := [::41789%num;41785%num;41784%num;41698%num].
Lemma type_flow : check_type_targets targets (Fuint 1)
 (propagate_node_types dut_add_wen_nodes (frontier_type_table fields)) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma node_tags : all (fun st => match st with Snode _ _ => true | _ => false end) dut_add_wen_nodes = true.
Proof. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.type_env firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids TE.vtyp fields.
Lemma field_frame id typ : List.In (id,typ) fields ->
 all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside id) lo_module_0_stmts = true.
Proof.
 move=> Member. move: field_frames. generalize lo_module_0_stmts => statements.
 elim: statements => [|st tail IH] //=.
 move/andP=> [Row Tail]. apply/andP; split.
 - exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Row Member).
 - exact (IH Tail).
Qed.
Lemma field_type {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id typ :
 List.In (id,typ) fields -> TE.vtyp id (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = typ.
Proof.
 move=> Member. apply (NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct.
   exact (eqP (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types Member)).
 - exact (field_frame id typ Member).
Qed.
Lemma target_type {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id targets -> TE.vtyp id (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1.
Proof.
 move=> Member.
 apply (checked_type_targets_sound fields dut_add_wen_nodes targets (Fuint 1) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - apply List.Forall_forall. move=> [key typ] Front. exact (field_type view key typ Front).
 - apply (formal_node_equations_give_type_equations choices phase [::]
     (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) dut_add_wen_nodes).
   apply List.Forall_forall. move=> st InNodes.
   have Tag := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ node_tags InNodes.
   have Pending : List.In st (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
   { apply control_equation_pending.
     cbn [dut_add_wen_nodes List.In] in InNodes.
     cbn [control_equation_statements List.In]. tauto. }
   destruct st; try discriminate Tag. exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
 - exact type_flow.
 - exact Member.
Qed.
Print Assumptions target_type.
End EffectiveWriteIntentBindings.
