From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel DUTMULResultBindings ActualFlatEdgeView ActualRegisterLane NutCoreValidIfEdgeTypes ValueFlowCertificates ValueFlowTypedTargets TypeFlowCertificates LoExpressionFacts ParameterizedRFTransitionCone MemoryQueueControlStep.
From NutProof Require Import DUTMULResultTypes.
Module DUTMULResultFacts.







Inductive operation := MulOp.
Definition tag(op:operation):nat:=0.
Definition control_nodes:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_18596;lo_module_0_stmt_18601;lo_module_0_stmt_18658;lo_module_0_stmt_18659].
Definition frontier op:=[::(41547%num,(Fuint 7,from_nat 7(tag op)))].
Definition control_fields(op:operation):seq(VarOrder.T*bool):=[::(44382%num,false);(44427%num,false);(44440%num,true)].
Lemma type_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) NutProof.DUTMULResultBindings.DUTMULResultBindings.type_nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_included : List.Forall (fun st=>List.In st NutProof.DUTMULResultBindings.DUTMULResultBindings.statements) NutProof.DUTMULResultBindings.DUTMULResultBindings.type_nodes.
Proof. unfold NutProof.DUTMULResultBindings.DUTMULResultBindings.type_nodes. repeat (apply List.Forall_cons;[cbn [NutProof.DUTMULResultBindings.DUTMULResultBindings.statements List.In];tauto|]). constructor. Qed.
Lemma control_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) control_nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_included : List.Forall (fun st=>List.In st NutProof.DUTMULResultBindings.DUTMULResultBindings.statements) control_nodes.
Proof. unfold control_nodes. repeat (apply List.Forall_cons;[cbn [NutProof.DUTMULResultBindings.DUTMULResultBindings.statements List.In];tauto|]). constructor. Qed.
Lemma control_certificate op : all (fun field=>NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target field.1 (Fuint 1) [::field.2]
 (NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier op) control_nodes)) (control_fields op)=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Local Opaque NutCoreModel.lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp firrtl.LoCircuit.LoCircuit.fit.
Lemma wire_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier typ :
 List.In (identifier,typ) DUTMULResultBindings.DUTMULResultBindings.wires ->
 TE.vtyp identifier (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=> Member.
 exact (DUTMULResultTypes.DUTMULResultTypes.field_type view identifier typ Member).
Qed.
Lemma actual_nodes {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) nodes :
 all (fun st=>match st with Snode _ _=>true|_=>false end) nodes=true ->
 List.Forall (fun st=>List.In st NutProof.DUTMULResultBindings.DUTMULResultBindings.statements) nodes ->
 List.Forall (NutProof.ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) nodes.
Proof.
 move=> Tags Included. apply List.Forall_forall. move=> st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Tags Member.
 have InB:=(proj1 (List.Forall_forall _ _) Included) st Member.
 have Pending:=NutProof.DUTMULResultBindings.DUTMULResultBindings.pending st InB. destruct st; try discriminate Tag.
 exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Lemma type_facts {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 frontier_type_facts (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) NutProof.DUTMULResultBindings.DUTMULResultBindings.type_frontier /\
 List.Forall (type_node_equation (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)) NutProof.DUTMULResultBindings.DUTMULResultBindings.type_nodes.
Proof.
 split.
 - apply List.Forall_forall. move=> [id typ] Member. exact (wire_type view id typ Member).
 - apply (formal_node_equations_give_type_equations choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   exact (actual_nodes view NutProof.DUTMULResultBindings.DUTMULResultBindings.type_nodes type_tags type_included).
Qed.
Lemma type64 {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier NutProof.DUTMULResultBindings.DUTMULResultBindings.targets64 -> TE.vtyp identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound NutProof.DUTMULResultBindings.DUTMULResultBindings.type_frontier NutProof.DUTMULResultBindings.DUTMULResultBindings.type_nodes NutProof.DUTMULResultBindings.DUTMULResultBindings.targets64 (Fuint 64) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Frontiers Equations NutProof.DUTMULResultBindings.DUTMULResultBindings.certificate64 identifier Member).
Qed.
Lemma type1 {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier NutProof.DUTMULResultBindings.DUTMULResultBindings.targets1 -> TE.vtyp identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound NutProof.DUTMULResultBindings.DUTMULResultBindings.type_frontier NutProof.DUTMULResultBindings.DUTMULResultBindings.type_nodes NutProof.DUTMULResultBindings.DUTMULResultBindings.targets1 (Fuint 1) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Frontiers Equations NutProof.DUTMULResultBindings.DUTMULResultBindings.certificate1 identifier Member).
Qed.
Lemma type7 {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier NutProof.DUTMULResultBindings.DUTMULResultBindings.targets7 -> TE.vtyp identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7.
Proof.
 move=> Member. have [Frontiers Equations]:=type_facts view.
 exact (checked_type_targets_sound NutProof.DUTMULResultBindings.DUTMULResultBindings.type_frontier NutProof.DUTMULResultBindings.DUTMULResultBindings.type_nodes NutProof.DUTMULResultBindings.DUTMULResultBindings.targets7 (Fuint 7) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Frontiers Equations NutProof.DUTMULResultBindings.DUTMULResultBindings.certificate7 identifier Member).
Qed.
Theorem control_value {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) op identifier bit :
 Store.acc (41547%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 (tag op) ->
 List.In (identifier,bit) (control_fields op) -> Store.acc identifier (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::bit].
Proof.
 move=> Selected Member.
 have Frontiers:NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier op).
 { constructor; last constructor. split; last exact Selected.
   apply (type7 view). cbn [NutProof.DUTMULResultBindings.DUTMULResultBindings.targets7 List.In];tauto. }
 have Equations:=actual_nodes view control_nodes control_tags control_included.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (control_certificate op) Member.
 exact (proj2 (NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) Frontiers Equations Check)).
Qed.
Print Assumptions control_value.
End DUTMULResultFacts.
