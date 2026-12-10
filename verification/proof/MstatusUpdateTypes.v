From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualSelectedNodeEquations TypeFlowCertificates NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes MstatusUpdateTypesBindings.
Module MstatusUpdateTypes.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Lemma frontier_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id typ :
 List.In (id,typ) MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.frontier -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as [table Run].
 have Check:=MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.canonical_wires. unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.checked_wires in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member.
 move/eqP:Found=>Found.
 exact (NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id typ Found).
Qed.
Local Opaque TypeFlowCertificates.check_type_targets TypeFlowCertificates.propagate_node_types TypeFlowCertificates.frontier_type_table.
Theorem actual_checked_types {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) targets typ :
 TypeFlowCertificates.check_type_targets targets typ MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.propagated=true ->
 forall id,List.In id targets -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Check. pose te:=ActualFlatEdgeView.ActualFlatEdgeView.view_types view. pose store:=LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.statements MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.source_nodes MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.pending.
 have Equations:=TypeFlowCertificates.formal_node_equations_give_type_equations choices phase [::] te store MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.statements Facts.
 have Front:TypeFlowCertificates.frontier_type_facts te MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.frontier.
 { unfold TypeFlowCertificates.frontier_type_facts,MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.frontier.
 constructor; first exact (frontier_type view (9626%num) (Fuint 2) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.frontier;do 0 right;left;reflexivity)).
 constructor; first exact (frontier_type view (9688%num) (Fuint 64) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.frontier;do 1 right;left;reflexivity)).
 constructor; first exact (frontier_type view (41901%num) (Fuint 64) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.frontier;do 2 right;left;reflexivity)).
 constructor; first exact (frontier_type view (41960%num) (Fuint 2) ltac:(unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.frontier;do 3 right;left;reflexivity)).
 constructor. }
 unfold MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.propagated in Check.
 exact (TypeFlowCertificates.checked_type_targets_sound MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.frontier MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.statements targets typ te Front Equations Check).
Qed.
Theorem actual_uint1 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint1 -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact (actual_checked_types view MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint1 (Fuint 1) MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.cert_uint1 id). Qed.
Theorem actual_uint2 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint2 -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2.
Proof. exact (actual_checked_types view MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint2 (Fuint 2) MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.cert_uint2 id). Qed.
Theorem actual_uint3 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint3 -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3.
Proof. exact (actual_checked_types view MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint3 (Fuint 3) MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.cert_uint3 id). Qed.
Theorem actual_uint4 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint4 -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4.
Proof. exact (actual_checked_types view MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint4 (Fuint 4) MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.cert_uint4 id). Qed.
Theorem actual_uint6 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint6 -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6.
Proof. exact (actual_checked_types view MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint6 (Fuint 6) MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.cert_uint6 id). Qed.
Theorem actual_uint7 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint7 -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7.
Proof. exact (actual_checked_types view MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint7 (Fuint 7) MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.cert_uint7 id). Qed.
Theorem actual_uint8 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint8 -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 8.
Proof. exact (actual_checked_types view MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint8 (Fuint 8) MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.cert_uint8 id). Qed.
Theorem actual_uint9 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint9 -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 9.
Proof. exact (actual_checked_types view MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint9 (Fuint 9) MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.cert_uint9 id). Qed.
Theorem actual_uint11 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint11 -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 11.
Proof. exact (actual_checked_types view MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint11 (Fuint 11) MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.cert_uint11 id). Qed.
Theorem actual_uint12 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint12 -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 12.
Proof. exact (actual_checked_types view MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint12 (Fuint 12) MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.cert_uint12 id). Qed.
Theorem actual_uint13 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint13 -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 13.
Proof. exact (actual_checked_types view MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint13 (Fuint 13) MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.cert_uint13 id). Qed.
Theorem actual_uint15 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint15 -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 15.
Proof. exact (actual_checked_types view MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint15 (Fuint 15) MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.cert_uint15 id). Qed.
Theorem actual_uint17 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint17 -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 17.
Proof. exact (actual_checked_types view MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint17 (Fuint 17) MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.cert_uint17 id). Qed.
Theorem actual_uint25 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint25 -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 25.
Proof. exact (actual_checked_types view MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint25 (Fuint 25) MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.cert_uint25 id). Qed.
Theorem actual_uint26 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint26 -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 26.
Proof. exact (actual_checked_types view MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint26 (Fuint 26) MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.cert_uint26 id). Qed.
Theorem actual_uint27 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint27 -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 27.
Proof. exact (actual_checked_types view MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint27 (Fuint 27) MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.cert_uint27 id). Qed.
Theorem actual_uint28 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint28 -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 28.
Proof. exact (actual_checked_types view MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint28 (Fuint 28) MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.cert_uint28 id). Qed.
Theorem actual_uint30 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint30 -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 30.
Proof. exact (actual_checked_types view MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint30 (Fuint 30) MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.cert_uint30 id). Qed.
Theorem actual_uint41 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint41 -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 41.
Proof. exact (actual_checked_types view MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint41 (Fuint 41) MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.cert_uint41 id). Qed.
Theorem actual_uint42 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint42 -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 42.
Proof. exact (actual_checked_types view MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint42 (Fuint 42) MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.cert_uint42 id). Qed.
Theorem actual_uint47 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint47 -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 47.
Proof. exact (actual_checked_types view MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint47 (Fuint 47) MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.cert_uint47 id). Qed.
Theorem actual_uint49 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint49 -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 49.
Proof. exact (actual_checked_types view MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint49 (Fuint 49) MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.cert_uint49 id). Qed.
Theorem actual_uint63 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint63 -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 63.
Proof. exact (actual_checked_types view MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint63 (Fuint 63) MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.cert_uint63 id). Qed.
Theorem actual_uint64 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64 -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof. exact (actual_checked_types view MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.targets_uint64 (Fuint 64) MstatusUpdateTypesBindings.MstatusUpdateTypesBindings.cert_uint64 id). Qed.
Print Assumptions actual_uint64.
Print Assumptions actual_checked_types.
End MstatusUpdateTypes.
