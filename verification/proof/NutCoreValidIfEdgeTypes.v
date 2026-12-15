From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel TypeFlowCertificates NutCoreValidIfTypeTable
 NutCoreValidIfTypeBindings NutCorePayloadObligations ActualFlatEdgeView X0ConnectionEquations.
Module NutCoreValidIfEdgeTypes.







Local Opaque lo_module_0_stmts NutProof.NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.nodes NutProof.NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Lemma all_from_members (V : Type) (pred : V -> bool) xs :
 (forall x, List.In x xs -> pred x = true) -> all pred xs = true.
Proof.
 induction xs as [|head tail IH]; intro Members; [reflexivity|].
 cbn. rewrite (Members head (or_introl Logic.eq_refl)).
 apply IH. intros x Member. apply Members. right. exact Member.
Qed.
Lemma initial_key_frame id typ : TE.find id NutProof.NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.initial_table = Some typ ->
 all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside id) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts) = true.
Proof.
 intro Found. apply all_from_members. intros st Member.
 unfold firrtl.LoCircuit.LoCircuit.pending in Member. apply List.filter_In in Member. destruct Member as [Member _].
 pose proof (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.NutCoreValidIfTypeBindings.NutCoreValidIfTypeBindings.initial_nodes_disjoint Member) as Outside.
 destruct st; cbn [NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside]; try reflexivity.
 apply/negP. move/eqP => Equal. subst s.
 cbn [NutProof.NutCoreValidIfTypeBindings.NutCoreValidIfTypeBindings.node_initial_disjoint] in Outside. rewrite Found in Outside. discriminate.
Qed.
Theorem view_initial_agreement {choices phase previous inputs states}
 (view : NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 type_table_agrees NutProof.NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.initial_table (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view).
Proof.
 intros id typ Found.
 have Frame : TE.find id (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) =
   TE.find id (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts).
 { eapply NutProof.X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame; [exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_settle view)|].
   exact (initial_key_frame id typ Found). }
 unfold TE.vtyp. rewrite Frame. unfold NutProof.NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.initial_table in Found.
 rewrite Found. reflexivity.
Qed.
Theorem view_node_type_equations {choices phase previous inputs states}
 (view : NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (type_node_equation (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)) NutProof.NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.nodes.
Proof.
 apply List.Forall_forall. intros st Member.
 pose proof (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.NutCoreValidIfTypeBindings.NutCoreValidIfTypeBindings.nodes_are_nodes Member) as Node.
 destruct st; try discriminate.
 have Pending : List.In (@Snode VarOrder.T s f) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split; [exact (NutProof.NutCoreValidIfTypeBindings.NutCoreValidIfTypeBindings.nodes_member _ Member)|reflexivity]. }
 exact (proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view s f Pending)).
Qed.
Theorem view_canonical_agreement {choices phase previous inputs states}
 (view : NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) table :
 NutProof.NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result = Some table -> type_table_agrees table (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view).
Proof.
 intro Run. exact (NutProof.NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_agreement _ table (view_initial_agreement view)
   (view_node_type_equations view) Run).
Qed.
Theorem view_all_payload_obligations {choices phase previous inputs states}
 (view : NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) st :
 List.In st lo_module_0_stmts ->
 match st with Snode _ body | Sfcnct _ body =>
 LoFormalExpr.LoFormalExpr.explicit_invalid_payload_types body (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = true
 | _ => True end.
Proof.
 intro Member. destruct NutProof.NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as [table Run].
 exact (NutProof.NutCorePayloadObligations.NutCorePayloadObligations.actual_node_or_connection_explicit st (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) table Member
   (view_initial_agreement view) (view_node_type_equations view) Run).
Qed.
Print Assumptions view_initial_agreement.
Print Assumptions view_all_payload_obligations.
End NutCoreValidIfEdgeTypes.
