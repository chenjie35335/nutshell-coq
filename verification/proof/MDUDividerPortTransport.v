From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUDividerFunctionTransport MDUDividerOperandTransport MDUDividerPortBindings MDUInputPorts MDUDividerCaptureFields ValueFlowCertificates ValueFlowRunShape.
Module MDUDividerPortTransport.




Definition frontier func left right:seq(VarOrder.T*(fgtyp*bits)):=[::(41547%num,(Fuint 7,func));(41549%num,(Fuint 64,left));(41548%num,(Fuint 64,right))].
Definition targets:seq(VarOrder.T*fgtyp):=[::(44389%num,Fuint 64);(44387%num,Fuint 64);(44385%num,Fuint 1)].
Lemma nodes_tags:all(fun st=>match st with Snode _ _=>true|_=>false end)MDUDividerPortBindings.MDUDividerPortBindings.nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma included:List.Forall(fun st=>List.In st MDUDividerPortBindings.MDUDividerPortBindings.statements)MDUDividerPortBindings.MDUDividerPortBindings.nodes.
Proof. unfold MDUDividerPortBindings.MDUDividerPortBindings.nodes. repeat(apply List.Forall_cons;[cbn[MDUDividerPortBindings.MDUDividerPortBindings.statements List.In];tauto|]). constructor. Qed.

Lemma shape_exists func left right:
 exists table,ValueFlowRunShape.ValueFlowRunShape.run(frontier func left right)MDUDividerPortBindings.MDUDividerPortBindings.nodes=Some table.
Proof. eexists. vm_compute. reflexivity. Qed.
Lemma shape_types func left right:
 match ValueFlowRunShape.ValueFlowRunShape.run(frontier func left right)MDUDividerPortBindings.MDUDividerPortBindings.nodes with
 |Some table=>all(fun field=>TE.find field.1 table==Some field.2)targets
 |None=>false end=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque MDUDividerPortBindings.MDUDividerPortBindings.nodes ValueFlowCertificates.ValueFlowCertificates.run_value_flow ValueFlowRunShape.ValueFlowRunShape.run ValueFlowRunShape.ValueFlowRunShape.propagate.
Lemma run_exists func left right:exists result,ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier func left right)MDUDividerPortBindings.MDUDividerPortBindings.nodes=Some result.
Proof.
 have[table Shape]:=shape_exists func left right.
 have[values Run]:=ValueFlowRunShape.ValueFlowRunShape.run_total(frontier func left right)MDUDividerPortBindings.MDUDividerPortBindings.nodes table Shape.
 exists(table,values). exact Run.
Qed.
Lemma run_projects func left right table values:
 ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier func left right)MDUDividerPortBindings.MDUDividerPortBindings.nodes=Some(table,values) ->
 ValueFlowRunShape.ValueFlowRunShape.run(frontier func left right)MDUDividerPortBindings.MDUDividerPortBindings.nodes=Some table.
Proof. move=>Run. exact(ValueFlowRunShape.ValueFlowRunShape.run_projects(frontier func left right)MDUDividerPortBindings.MDUDividerPortBindings.nodes table values Run). Qed.
Lemma run_types func left right:
 match ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier func left right)MDUDividerPortBindings.MDUDividerPortBindings.nodes with
 |Some(table,values)=>all(fun field=>TE.find field.1 table==Some field.2)targets
 |None=>false end=true.
Proof.
 have Check:=shape_types func left right.
 case Run:(ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier func left right)MDUDividerPortBindings.MDUDividerPortBindings.nodes)=>[[table values]|].
 - by rewrite(run_projects func left right table values Run)in Check.
 - have[result Exists]:=run_exists func left right. rewrite Run in Exists. discriminate Exists.
Qed.
Lemma actual_nodes {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))MDUDividerPortBindings.MDUDividerPortBindings.nodes.
Proof.
 apply List.Forall_forall. move=>st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ nodes_tags Member.
 have Pending:=MDUDividerPortBindings.MDUDividerPortBindings.pending st((proj1(List.Forall_forall _ _)included)st Member).
 destruct st;try discriminate Tag. exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Lemma frontiers {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (frontier(Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 repeat(apply List.Forall_cons;[split;[apply MDUInputPorts.MDUInputPorts.field_type;cbn[MDUInputPorts.MDUInputPorts.fields List.In];tauto|reflexivity]|]). constructor.
Qed.
Theorem node_values_agree {choices p0 old0 i0 s0 p1 old1 i1 s1}
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 old0 i0 s0)(v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 old1 i1 s1)id typ:
 Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store v1) ->
 Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store v1) ->
 Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store v1) ->
 List.In(id,typ)targets ->Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 move=>Function Left Right Member.
 set fields:=frontier(Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))(Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))(Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)).
 have F0:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)fields by exact(frontiers v0).
 have F1:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)fields by rewrite /fields Function Left Right;exact(frontiers v1).
 have[[table values]Run]:=run_exists(Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))(Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))(Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)).
 have Check:=run_types(Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))(Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))(Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)).
 rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member. move/eqP:Found=>Found.
 have[_ A0]:=ValueFlowRunShape.ValueFlowRunShape.run_agrees fields MDUDividerPortBindings.MDUDividerPortBindings.nodes choices p0[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)(ActualRegisterLane.ActualRegisterLane.lane_store v0)table values F0(actual_nodes v0)Run.
 have[_ A1]:=ValueFlowRunShape.ValueFlowRunShape.run_agrees fields MDUDividerPortBindings.MDUDividerPortBindings.nodes choices p1[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types v1)(ActualRegisterLane.ActualRegisterLane.lane_store v1)table values F1(actual_nodes v1)Run.
 by rewrite(A0 id typ Found)(A1 id typ Found).
Qed.
Theorem actual_ports_agree {choices p0 old0 i0 s0 p1 old1 i1 s1}
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 old0 i0 s0)(v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 old1 i1 s1):
 Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store v1) ->
 Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store v1) ->
 Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store v1) ->
 Store.acc 44390%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 44390%num(ActualRegisterLane.ActualRegisterLane.lane_store v1) /\
 Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store v1) /\
 Store.acc 44386%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=Store.acc 44386%num(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 move=>Function Left Right.
 have A:=node_values_agree v0 v1 44389%num(Fuint 64)Function Left Right ltac:(cbn[targets List.In];tauto).
 have D:=node_values_agree v0 v1 44387%num(Fuint 64)Function Left Right ltac:(cbn[targets List.In];tauto).
 have S:=node_values_agree v0 v1 44385%num(Fuint 1)Function Left Right ltac:(cbn[targets List.In];tauto).
 have P44390_0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection v0 44390%num 44389%num 64 ltac:(apply MDUDividerPortBindings.MDUDividerPortBindings.pending;cbn[MDUDividerPortBindings.MDUDividerPortBindings.statements List.In];tauto)ltac:(apply MDUDividerCaptureFields.MDUDividerCaptureFields.field_type;cbn[MDUDividerCaptureFields.MDUDividerCaptureFields.fields List.In];tauto).
 have P44390_1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection v1 44390%num 44389%num 64 ltac:(apply MDUDividerPortBindings.MDUDividerPortBindings.pending;cbn[MDUDividerPortBindings.MDUDividerPortBindings.statements List.In];tauto)ltac:(apply MDUDividerCaptureFields.MDUDividerCaptureFields.field_type;cbn[MDUDividerCaptureFields.MDUDividerCaptureFields.fields List.In];tauto).
 have P44388_0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection v0 44388%num 44387%num 64 ltac:(apply MDUDividerPortBindings.MDUDividerPortBindings.pending;cbn[MDUDividerPortBindings.MDUDividerPortBindings.statements List.In];tauto)ltac:(apply MDUDividerCaptureFields.MDUDividerCaptureFields.field_type;cbn[MDUDividerCaptureFields.MDUDividerCaptureFields.fields List.In];tauto).
 have P44388_1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection v1 44388%num 44387%num 64 ltac:(apply MDUDividerPortBindings.MDUDividerPortBindings.pending;cbn[MDUDividerPortBindings.MDUDividerPortBindings.statements List.In];tauto)ltac:(apply MDUDividerCaptureFields.MDUDividerCaptureFields.field_type;cbn[MDUDividerCaptureFields.MDUDividerCaptureFields.fields List.In];tauto).
 have P44386_0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection v0 44386%num 44385%num 1 ltac:(apply MDUDividerPortBindings.MDUDividerPortBindings.pending;cbn[MDUDividerPortBindings.MDUDividerPortBindings.statements List.In];tauto)ltac:(apply MDUDividerCaptureFields.MDUDividerCaptureFields.field_type;cbn[MDUDividerCaptureFields.MDUDividerCaptureFields.fields List.In];tauto).
 have P44386_1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection v1 44386%num 44385%num 1 ltac:(apply MDUDividerPortBindings.MDUDividerPortBindings.pending;cbn[MDUDividerPortBindings.MDUDividerPortBindings.statements List.In];tauto)ltac:(apply MDUDividerCaptureFields.MDUDividerCaptureFields.field_type;cbn[MDUDividerCaptureFields.MDUDividerCaptureFields.fields List.In];tauto).
 rewrite P44390_0 P44390_1 P44388_0 P44388_1 P44386_0 P44386_1 A D S.
 repeat split;reflexivity.
Qed.
Theorem same_receipt_ports choices k states tokens stores current previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->current=Some req ->
 Store.acc 44390%num(MDUDividerRequestGhost.MDUDividerRequestGhost.launch req)=Store.acc 44390%num(ActualRegisterLane.ActualRegisterLane.lane_store view) /\
 Store.acc 44388%num(MDUDividerRequestGhost.MDUDividerRequestGhost.launch req)=Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store view) /\
 Store.acc 44386%num(MDUDividerRequestGhost.MDUDividerRequestGhost.launch req)=Store.acc 44386%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Ghost Current.
 have Function:=MDUDividerFunctionTransport.MDUDividerFunctionTransport.same_receipt_function choices k states tokens stores current previous inputs view req Ghost Current.
 have[Left Right]:=MDUDividerOperandTransport.MDUDividerOperandTransport.same_launch_operands choices k states tokens stores current previous inputs view req Ghost Current.
 have[Born _]:=MDUDividerRequestGhost.MDUDividerRequestGhost.history_sources choices k states tokens stores current Ghost req Current.
 destruct Born as[birth[ss[ts[ms[pp[ii[launch_view[History Facts]]]]]]]].
 have Launch:=proj1(proj2 Facts).
 rewrite Launch in Function,Left,Right|-*.
 exact(actual_ports_agree launch_view view Function(Logic.eq_sym Left)(Logic.eq_sym Right)).
Qed.
Print Assumptions actual_ports_agree.
Print Assumptions same_receipt_ports.
Print Assumptions node_values_agree.
End MDUDividerPortTransport.
