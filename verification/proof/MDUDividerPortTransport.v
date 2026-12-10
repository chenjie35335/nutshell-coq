From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUDividerFunctionTransport MDUDividerOperandTransport MDUDividerPortBindings MDUInputPorts MDUDividerCaptureFields ValueFlowCertificates ValueFlowRunShape.
Module MDUDividerPortTransport.
Module B:=MDUDividerPortBindings.MDUDividerPortBindings.
Module F:=ValueFlowCertificates.ValueFlowCertificates.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Definition frontier func left right:seq(VarOrder.T*(fgtyp*bits)):=[::(41547%num,(Fuint 7,func));(41549%num,(Fuint 64,left));(41548%num,(Fuint 64,right))].
Definition targets:seq(VarOrder.T*fgtyp):=[::(44389%num,Fuint 64);(44387%num,Fuint 64);(44385%num,Fuint 1)].
Lemma nodes_tags:all(fun st=>match st with Snode _ _=>true|_=>false end)B.nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma included:List.Forall(fun st=>List.In st B.statements)B.nodes.
Proof. unfold B.nodes. repeat(apply List.Forall_cons;[cbn[B.statements List.In];tauto|]). constructor. Qed.
Module R:=ValueFlowRunShape.ValueFlowRunShape.
Lemma shape_exists func left right:
 exists table,R.run(frontier func left right)B.nodes=Some table.
Proof. eexists. vm_compute. reflexivity. Qed.
Lemma shape_types func left right:
 match R.run(frontier func left right)B.nodes with
 |Some table=>all(fun field=>TE.find field.1 table==Some field.2)targets
 |None=>false end=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque B.nodes F.run_value_flow R.run R.propagate.
Lemma run_exists func left right:exists result,F.run_value_flow(frontier func left right)B.nodes=Some result.
Proof.
 have[table Shape]:=shape_exists func left right.
 have[values Run]:=R.run_total(frontier func left right)B.nodes table Shape.
 exists(table,values). exact Run.
Qed.
Lemma run_projects func left right table values:
 F.run_value_flow(frontier func left right)B.nodes=Some(table,values) ->
 R.run(frontier func left right)B.nodes=Some table.
Proof. move=>Run. exact(R.run_projects(frontier func left right)B.nodes table values Run). Qed.
Lemma run_types func left right:
 match F.run_value_flow(frontier func left right)B.nodes with
 |Some(table,values)=>all(fun field=>TE.find field.1 table==Some field.2)targets
 |None=>false end=true.
Proof.
 have Check:=shape_types func left right.
 case Run:(F.run_value_flow(frontier func left right)B.nodes)=>[[table values]|].
 - by rewrite(run_projects func left right table values Run)in Check.
 - have[result Exists]:=run_exists func left right. rewrite Run in Exists. discriminate Exists.
Qed.
Lemma actual_nodes {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 List.Forall(F.actual_node_equation choices phase[::](V.view_types view)(L.lane_store view))B.nodes.
Proof.
 apply List.Forall_forall. move=>st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ nodes_tags Member.
 have Pending:=B.pending st((proj1(List.Forall_forall _ _)included)st Member).
 destruct st;try discriminate Tag. exact(V.view_nodes view _ _ Pending).
Qed.
Lemma frontiers {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 F.frontier_facts(V.view_types view)(L.lane_store view)
 (frontier(Store.acc 41547%num(L.lane_store view))(Store.acc 41549%num(L.lane_store view))(Store.acc 41548%num(L.lane_store view))).
Proof.
 repeat(apply List.Forall_cons;[split;[apply MDUInputPorts.MDUInputPorts.field_type;cbn[MDUInputPorts.MDUInputPorts.fields List.In];tauto|reflexivity]|]). constructor.
Qed.
Theorem node_values_agree {choices p0 old0 i0 s0 p1 old1 i1 s1}
 (v0:V.edge_view choices p0 old0 i0 s0)(v1:V.edge_view choices p1 old1 i1 s1)id typ:
 Store.acc 41547%num(L.lane_store v0)=Store.acc 41547%num(L.lane_store v1) ->
 Store.acc 41549%num(L.lane_store v0)=Store.acc 41549%num(L.lane_store v1) ->
 Store.acc 41548%num(L.lane_store v0)=Store.acc 41548%num(L.lane_store v1) ->
 List.In(id,typ)targets ->Store.acc id(L.lane_store v0)=Store.acc id(L.lane_store v1).
Proof.
 move=>Function Left Right Member.
 set fields:=frontier(Store.acc 41547%num(L.lane_store v0))(Store.acc 41549%num(L.lane_store v0))(Store.acc 41548%num(L.lane_store v0)).
 have F0:F.frontier_facts(V.view_types v0)(L.lane_store v0)fields by exact(frontiers v0).
 have F1:F.frontier_facts(V.view_types v1)(L.lane_store v1)fields by rewrite /fields Function Left Right;exact(frontiers v1).
 have[[table values]Run]:=run_exists(Store.acc 41547%num(L.lane_store v0))(Store.acc 41549%num(L.lane_store v0))(Store.acc 41548%num(L.lane_store v0)).
 have Check:=run_types(Store.acc 41547%num(L.lane_store v0))(Store.acc 41549%num(L.lane_store v0))(Store.acc 41548%num(L.lane_store v0)).
 rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member. move/eqP:Found=>Found.
 have[_ A0]:=R.run_agrees fields B.nodes choices p0[::](V.view_types v0)(L.lane_store v0)table values F0(actual_nodes v0)Run.
 have[_ A1]:=R.run_agrees fields B.nodes choices p1[::](V.view_types v1)(L.lane_store v1)table values F1(actual_nodes v1)Run.
 by rewrite(A0 id typ Found)(A1 id typ Found).
Qed.
Theorem actual_ports_agree {choices p0 old0 i0 s0 p1 old1 i1 s1}
 (v0:V.edge_view choices p0 old0 i0 s0)(v1:V.edge_view choices p1 old1 i1 s1):
 Store.acc 41547%num(L.lane_store v0)=Store.acc 41547%num(L.lane_store v1) ->
 Store.acc 41549%num(L.lane_store v0)=Store.acc 41549%num(L.lane_store v1) ->
 Store.acc 41548%num(L.lane_store v0)=Store.acc 41548%num(L.lane_store v1) ->
 Store.acc 44390%num(L.lane_store v0)=Store.acc 44390%num(L.lane_store v1) /\
 Store.acc 44388%num(L.lane_store v0)=Store.acc 44388%num(L.lane_store v1) /\
 Store.acc 44386%num(L.lane_store v0)=Store.acc 44386%num(L.lane_store v1).
Proof.
 move=>Function Left Right.
 have A:=node_values_agree v0 v1 44389%num(Fuint 64)Function Left Right ltac:(cbn[targets List.In];tauto).
 have D:=node_values_agree v0 v1 44387%num(Fuint 64)Function Left Right ltac:(cbn[targets List.In];tauto).
 have S:=node_values_agree v0 v1 44385%num(Fuint 1)Function Left Right ltac:(cbn[targets List.In];tauto).
 have P44390_0:=L.lane_reference_connection v0 44390%num 44389%num 64 ltac:(apply B.pending;cbn[B.statements List.In];tauto)ltac:(apply MDUDividerCaptureFields.MDUDividerCaptureFields.field_type;cbn[MDUDividerCaptureFields.MDUDividerCaptureFields.fields List.In];tauto).
 have P44390_1:=L.lane_reference_connection v1 44390%num 44389%num 64 ltac:(apply B.pending;cbn[B.statements List.In];tauto)ltac:(apply MDUDividerCaptureFields.MDUDividerCaptureFields.field_type;cbn[MDUDividerCaptureFields.MDUDividerCaptureFields.fields List.In];tauto).
 have P44388_0:=L.lane_reference_connection v0 44388%num 44387%num 64 ltac:(apply B.pending;cbn[B.statements List.In];tauto)ltac:(apply MDUDividerCaptureFields.MDUDividerCaptureFields.field_type;cbn[MDUDividerCaptureFields.MDUDividerCaptureFields.fields List.In];tauto).
 have P44388_1:=L.lane_reference_connection v1 44388%num 44387%num 64 ltac:(apply B.pending;cbn[B.statements List.In];tauto)ltac:(apply MDUDividerCaptureFields.MDUDividerCaptureFields.field_type;cbn[MDUDividerCaptureFields.MDUDividerCaptureFields.fields List.In];tauto).
 have P44386_0:=L.lane_reference_connection v0 44386%num 44385%num 1 ltac:(apply B.pending;cbn[B.statements List.In];tauto)ltac:(apply MDUDividerCaptureFields.MDUDividerCaptureFields.field_type;cbn[MDUDividerCaptureFields.MDUDividerCaptureFields.fields List.In];tauto).
 have P44386_1:=L.lane_reference_connection v1 44386%num 44385%num 1 ltac:(apply B.pending;cbn[B.statements List.In];tauto)ltac:(apply MDUDividerCaptureFields.MDUDividerCaptureFields.field_type;cbn[MDUDividerCaptureFields.MDUDividerCaptureFields.fields List.In];tauto).
 rewrite P44390_0 P44390_1 P44388_0 P44388_1 P44386_0 P44386_1 A D S.
 repeat split;reflexivity.
Qed.
Theorem same_receipt_ports choices k states tokens stores current previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->current=Some req ->
 Store.acc 44390%num(MDUDividerRequestGhost.MDUDividerRequestGhost.launch req)=Store.acc 44390%num(L.lane_store view) /\
 Store.acc 44388%num(MDUDividerRequestGhost.MDUDividerRequestGhost.launch req)=Store.acc 44388%num(L.lane_store view) /\
 Store.acc 44386%num(MDUDividerRequestGhost.MDUDividerRequestGhost.launch req)=Store.acc 44386%num(L.lane_store view).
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
