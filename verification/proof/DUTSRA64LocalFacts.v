From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel DUTSLL64Bindings ActualFlatEdgeView ActualRegisterLane NutCoreValidIfEdgeTypes ValueFlowCertificates ValueFlowTypedTargets TypeFlowCertificates LoExpressionFacts ParameterizedRFTransitionCone MemoryQueueControlStep.
From NutProof Require Import DUTALUBitwise64WireTypes.
Module DUTSRA64LocalFacts.







Inductive operation := SraOp.
Definition tag(op:operation):nat:=13.
Definition control_nodes:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_17020;lo_module_0_stmt_17022;lo_module_0_stmt_17024;lo_module_0_stmt_17028;lo_module_0_stmt_17039;lo_module_0_stmt_17041;lo_module_0_stmt_17043;lo_module_0_stmt_17045;lo_module_0_stmt_17047;lo_module_0_stmt_17049;lo_module_0_stmt_17051;lo_module_0_stmt_17053;lo_module_0_stmt_17055;lo_module_0_stmt_17066].
Definition frontier op:=[::(41617%num,(Fuint 7,from_nat 7(tag op)))].
Definition control_fields(op:operation):seq(VarOrder.T*bool):=[::(45854%num,false);(45851%num,false);(45848%num,false);(45840%num,false);(45838%num,false);(45835%num,false);(45832%num,false);(45830%num,false);(45827%num,false);(45824%num,false);(45820%num,true);(45813%num,false);(45637%num,false)].
Lemma type_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) NutProof.DUTSLL64Bindings.DUTSLL64Bindings.type_nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_included : List.Forall (fun st=>List.In st NutProof.DUTSLL64Bindings.DUTSLL64Bindings.statements) NutProof.DUTSLL64Bindings.DUTSLL64Bindings.type_nodes.
Proof. unfold NutProof.DUTSLL64Bindings.DUTSLL64Bindings.type_nodes. repeat (apply List.Forall_cons;[cbn [NutProof.DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto|]). constructor. Qed.
Lemma control_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) control_nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_included : List.Forall (fun st=>List.In st NutProof.DUTSLL64Bindings.DUTSLL64Bindings.statements) control_nodes.
Proof. unfold control_nodes. repeat (apply List.Forall_cons;[cbn [NutProof.DUTSLL64Bindings.DUTSLL64Bindings.statements List.In];tauto|]). constructor. Qed.
Lemma control_certificate op : all (fun field=>NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target field.1 (Fuint 1) [::field.2]
 (NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier op) control_nodes)) (control_fields op)=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Local Opaque NutCoreModel.lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp firrtl.LoCircuit.LoCircuit.fit.
Lemma wire_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier typ :
 List.In (identifier,typ) DUTSLL64Bindings.DUTSLL64Bindings.wires ->
 TE.vtyp identifier (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=> Member.
 exact (DUTALUBitwise64WireTypes.DUTALUBitwise64WireTypes.field_type view identifier typ Member).
Qed.
Lemma actual_nodes {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) nodes :
 all (fun st=>match st with Snode _ _=>true|_=>false end) nodes=true ->
 List.Forall (fun st=>List.In st NutProof.DUTSLL64Bindings.DUTSLL64Bindings.statements) nodes ->
 List.Forall (NutProof.ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) nodes.
Proof.
 move=> Tags Included. apply List.Forall_forall. move=> st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Tags Member.
 have InB:=(proj1 (List.Forall_forall _ _) Included) st Member.
 have Pending:=NutProof.DUTSLL64Bindings.DUTSLL64Bindings.pending st InB. destruct st; try discriminate Tag.
 exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Lemma type_facts {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 frontier_type_facts (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) NutProof.DUTSLL64Bindings.DUTSLL64Bindings.type_frontier /\
 List.Forall (type_node_equation (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)) NutProof.DUTSLL64Bindings.DUTSLL64Bindings.type_nodes.
Proof.
 split.
 - apply List.Forall_forall. move=> [id typ] Member. exact (wire_type view id typ Member).
 - apply (formal_node_equations_give_type_equations choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   exact (actual_nodes view NutProof.DUTSLL64Bindings.DUTSLL64Bindings.type_nodes type_tags type_included).
Qed.
Lemma type64 {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier NutProof.DUTSLL64Bindings.DUTSLL64Bindings.targets64 -> TE.vtyp identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound NutProof.DUTSLL64Bindings.DUTSLL64Bindings.type_frontier NutProof.DUTSLL64Bindings.DUTSLL64Bindings.type_nodes NutProof.DUTSLL64Bindings.DUTSLL64Bindings.targets64 (Fuint 64) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Frontiers Equations NutProof.DUTSLL64Bindings.DUTSLL64Bindings.certificate64 identifier Member).
Qed.
Lemma type65 {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier NutProof.DUTSLL64Bindings.DUTSLL64Bindings.targets65 -> TE.vtyp identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 65.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound NutProof.DUTSLL64Bindings.DUTSLL64Bindings.type_frontier NutProof.DUTSLL64Bindings.DUTSLL64Bindings.type_nodes NutProof.DUTSLL64Bindings.DUTSLL64Bindings.targets65 (Fuint 65) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Frontiers Equations NutProof.DUTSLL64Bindings.DUTSLL64Bindings.certificate65 identifier Member).
Qed.
Lemma type4 {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier NutProof.DUTSLL64Bindings.DUTSLL64Bindings.targets4 -> TE.vtyp identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound NutProof.DUTSLL64Bindings.DUTSLL64Bindings.type_frontier NutProof.DUTSLL64Bindings.DUTSLL64Bindings.type_nodes NutProof.DUTSLL64Bindings.DUTSLL64Bindings.targets4 (Fuint 4) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Frontiers Equations NutProof.DUTSLL64Bindings.DUTSLL64Bindings.certificate4 identifier Member).
Qed.
Lemma type1 {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier NutProof.DUTSLL64Bindings.DUTSLL64Bindings.targets1 -> TE.vtyp identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound NutProof.DUTSLL64Bindings.DUTSLL64Bindings.type_frontier NutProof.DUTSLL64Bindings.DUTSLL64Bindings.type_nodes NutProof.DUTSLL64Bindings.DUTSLL64Bindings.targets1 (Fuint 1) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Frontiers Equations NutProof.DUTSLL64Bindings.DUTSLL64Bindings.certificate1 identifier Member).
Qed.
Lemma type7 {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier NutProof.DUTSLL64Bindings.DUTSLL64Bindings.targets7 -> TE.vtyp identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound NutProof.DUTSLL64Bindings.DUTSLL64Bindings.type_frontier NutProof.DUTSLL64Bindings.DUTSLL64Bindings.type_nodes NutProof.DUTSLL64Bindings.DUTSLL64Bindings.targets7 (Fuint 7) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Frontiers Equations NutProof.DUTSLL64Bindings.DUTSLL64Bindings.certificate7 identifier Member).
Qed.
Lemma type6 {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier NutProof.DUTSLL64Bindings.DUTSLL64Bindings.targets6 -> TE.vtyp identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound NutProof.DUTSLL64Bindings.DUTSLL64Bindings.type_frontier NutProof.DUTSLL64Bindings.DUTSLL64Bindings.type_nodes NutProof.DUTSLL64Bindings.DUTSLL64Bindings.targets6 (Fuint 6) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Frontiers Equations NutProof.DUTSLL64Bindings.DUTSLL64Bindings.certificate6 identifier Member).
Qed.
Lemma type127 {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier NutProof.DUTSLL64Bindings.DUTSLL64Bindings.targets127 -> TE.vtyp identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 127.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound NutProof.DUTSLL64Bindings.DUTSLL64Bindings.type_frontier NutProof.DUTSLL64Bindings.DUTSLL64Bindings.type_nodes NutProof.DUTSLL64Bindings.DUTSLL64Bindings.targets127 (Fuint 127) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Frontiers Equations NutProof.DUTSLL64Bindings.DUTSLL64Bindings.certificate127 identifier Member).
Qed.
Theorem control_value {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) op identifier bit :
 Store.acc (41617%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 (tag op) ->
 List.In (identifier,bit) (control_fields op) -> Store.acc identifier (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::bit].
Proof.
 move=> Selected Member.
 have Frontiers:NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier op).
 { constructor; last constructor. split; last exact Selected.
   apply (type7 view). cbn [NutProof.DUTSLL64Bindings.DUTSLL64Bindings.targets7 List.In];tauto. }
 have Equations:=actual_nodes view control_nodes control_tags control_included.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (control_certificate op) Member.
 exact (proj2 (NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) Frontiers Equations Check)).
Qed.
Print Assumptions control_value.
End DUTSRA64LocalFacts.
