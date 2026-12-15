From Coq Require Import List ZArith Sorting.Permutation.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require NutCoreModel NutCoreSegmentCertificates NutCoreSegmentPending NutCoreSegmentSetup NutCoreSegmentStart NutCoreExecutionWitness TypeFlowCertificates CSRReplayTopoOrder CSRReplayTopoTypes CSRReplayTopoFrames CSRReplayMemoryControlTypes CSRReplayInitialTypeInvariant NutCoreValidIfTypeTable NutCoreValidIfTypeBindings NutCorePayloadObligations.
Module CSRReplayCompleteTypeWitness.
Local Opaque NutCoreModel.lo_module_0_stmts CSRReplayTopoOrder.CSRReplayTopoOrder.ids
 NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.nodes NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Lemma initial_tables_same : CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types = CSRReplayTopoTypes.CSRReplayTopoTypes.initial_types.
Proof.
 unfold CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types, CSRReplayTopoTypes.CSRReplayTopoTypes.initial_types. reflexivity.
Qed.
Lemma initial_known_same : CSRReplayTopoFrames.CSRReplayTopoFrames.initial_known = CSRReplayTopoTypes.CSRReplayTopoTypes.initial_known.
Proof. unfold CSRReplayTopoFrames.CSRReplayTopoFrames.initial_known, CSRReplayTopoTypes.CSRReplayTopoTypes.initial_known. reflexivity. Qed.
Lemma topo_statements_same : CSRReplayTopoFrames.CSRReplayTopoFrames.topo_statements =
 map NutCoreSegmentCertificates.nut_segment_code CSRReplayTopoOrder.CSRReplayTopoOrder.ids.
Proof. unfold CSRReplayTopoFrames.CSRReplayTopoFrames.topo_statements. reflexivity. Qed.
Local Opaque CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types
 CSRReplayTopoTypes.CSRReplayTopoTypes.initial_types CSRReplayTopoFrames.CSRReplayTopoFrames.topo_statements
 CSRReplayTopoTypes.CSRReplayTopoTypes.initial_known CSRReplayTopoFrames.CSRReplayTopoFrames.initial_known.
Definition result_types (result : LoFormalCircuit.LoFormalCircuit.settlement_result) : TE.env :=
 let '(_,types,_,_) := result in types.
Lemma history_keeps_initial_types choices phase path modules memories reads child
 todo known store types children executed final_store final_types final_known final_children :
 LoFormalNodeEquations.LoFormalNodeEquations.settlement_history choices phase path modules memories reads child
  todo known store types children executed final_store final_types final_known final_children ->
 List.incl todo NutCoreModel.lo_module_0_stmts ->
 TypeFlowCertificates.type_table_agrees CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types types ->
 TypeFlowCertificates.type_table_agrees CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types final_types.
Proof.
 move=>History. induction History; intros Included Agree.
 - exact Agree.
 - have Order:=LoFormalNodeEquations.LoFormalNodeEquations.choose_action_permutation _ _ _ _ H.
   have Member : List.In chosen NutCoreModel.lo_module_0_stmts.
   { apply Included. eapply Permutation_in; [apply Permutation_sym;exact Order|left;reflexivity]. }
   have Rest : List.incl rest NutCoreModel.lo_module_0_stmts.
   { move=>st InRest. apply Included. eapply Permutation_in; [apply Permutation_sym;exact Order|right;exact InRest]. }
   apply IHHistory; first exact Rest.
   exact (CSRReplayInitialTypeInvariant.CSRReplayInitialTypeInvariant.actual_action_preserves_initial_types
    choices phase path modules memories reads child chosen store types children next_store next_types newly_known next_children Member Agree H0).
Qed.
Theorem settle_keeps_initial_types choices phase path modules memories reads child fuel
 todo known store types children final_store final_types final_known final_children :
 List.incl todo NutCoreModel.lo_module_0_stmts ->
 TypeFlowCertificates.type_table_agrees CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types types ->
 LoFormalCircuit.LoFormalCircuit.settle choices phase path modules memories reads child fuel todo known store types children =
 Some (final_store,final_types,final_known,final_children) ->
 TypeFlowCertificates.type_table_agrees CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types final_types.
Proof.
 move=>Included Agree Run.
 have [executed History]:=LoFormalNodeEquations.LoFormalNodeEquations.successful_settle_history
  choices phase path modules memories reads child fuel todo known store types children final_store final_types final_known final_children Run.
 exact (history_keeps_initial_types choices phase path modules memories reads child todo known store types children executed final_store final_types final_known final_children History Included Agree).
Qed.
Lemma actual_pending_member_topo st : List.In st (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) ->
 List.In st CSRReplayTopoFrames.CSRReplayTopoFrames.topo_statements.
Proof.
 rewrite topo_statements_same.
 rewrite <- NutCoreSegmentPending.nut_segment_pending_code_correct.
 move=>Member. apply List.in_map_iff in Member. destruct Member as [id [Equal Member]]. subst st.
 apply List.in_map. exact (CSRReplayTopoOrder.CSRReplayTopoOrder.actual_member_topo id Member).
Qed.
Definition complete_type_table types :=
 TypeFlowCertificates.type_table_agrees CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types types /\
 (forall sink body, List.In (@Snode VarOrder.T sink body) NutCoreModel.lo_module_0_stmts ->
   TE.vtyp sink types = LoFirrtl.type_of_fexpr body types) /\
 (forall sink body, List.In (@Snode VarOrder.T sink body) NutCoreModel.lo_module_0_stmts ->
   LoFormalExpr.LoFormalExpr.explicit_invalid_payload_types body types = true).
Theorem actual_complete_type_table : exists types, complete_type_table types.
Proof.
 have [store [types [known [Result [Run Typed]]]]]:=CSRReplayTopoTypes.CSRReplayTopoTypes.actual_topological_type_witness.
 have Base : TypeFlowCertificates.type_table_agrees CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types
  CSRReplayTopoTypes.CSRReplayTopoTypes.initial_types.
 { rewrite <- initial_tables_same. intros id typ Found. unfold TE.vtyp. rewrite Found. reflexivity. }
 have Initial:=settle_keeps_initial_types NutCoreExecutionWitness.nut_witness_choices LoFormalExpr.LoFormalExpr.Initial [::]
  [::NutCoreModel.lo_module_0] NutCoreSegmentSetup.nut_seg_memories Store.empty NutCoreSegmentSetup.nut_seg_child
  (size CSRReplayTopoOrder.CSRReplayTopoOrder.ids)
  (map NutCoreSegmentCertificates.nut_segment_code CSRReplayTopoOrder.CSRReplayTopoOrder.ids)
  CSRReplayTopoTypes.CSRReplayTopoTypes.initial_known NutCoreSegmentStart.nut_seg_store_value
  CSRReplayTopoTypes.CSRReplayTopoTypes.initial_types [::] store types known [::]
  CSRReplayTopoTypes.CSRReplayTopoTypes.topo_statements_actual Base Run.
 have [Unique Disjoint]:=CSRReplayTopoFrames.CSRReplayTopoFrames.topo_target_invariants.
 rewrite topo_statements_same in Unique Disjoint. rewrite initial_known_same in Disjoint.
 have Nodes : forall sink body, List.In (@Snode VarOrder.T sink body) NutCoreModel.lo_module_0_stmts ->
  TE.vtyp sink types = LoFirrtl.type_of_fexpr body types.
 { move=>sink body Member.
   have Pending : List.In (@Snode VarOrder.T sink body) (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts).
   { apply List.filter_In. split; first exact Member. reflexivity. }
   have InTopo:=actual_pending_member_topo _ Pending.
   rewrite topo_statements_same in InTopo.
   have Equation:=LoFormalNodeEquations.LoFormalNodeEquations.successful_settle_node_equations
    NutCoreExecutionWitness.nut_witness_choices LoFormalExpr.LoFormalExpr.Initial [::] [::NutCoreModel.lo_module_0]
    NutCoreSegmentSetup.nut_seg_memories Store.empty NutCoreSegmentSetup.nut_seg_child
    (size CSRReplayTopoOrder.CSRReplayTopoOrder.ids)
    (map NutCoreSegmentCertificates.nut_segment_code CSRReplayTopoOrder.CSRReplayTopoOrder.ids)
    CSRReplayTopoTypes.CSRReplayTopoTypes.initial_known NutCoreSegmentStart.nut_seg_store_value
    CSRReplayTopoTypes.CSRReplayTopoTypes.initial_types [::] store types known [::]
    Run Unique Disjoint sink body InTopo.
   exact (proj1 Equation). }
 exists types. split; first exact Initial. split; first exact Nodes.
 move=>sink body Member.
 have CanonInitial : TypeFlowCertificates.type_table_agrees NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.initial_table types.
 { rewrite <- CSRReplayInitialTypeInvariant.CSRReplayInitialTypeInvariant.initial_type_tables_equal. exact Initial. }
 have CanonNodes : List.Forall (TypeFlowCertificates.type_node_equation types) NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.nodes.
 { apply List.Forall_forall. move=>st InNodes.
   have Shape:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _
    NutCoreValidIfTypeBindings.NutCoreValidIfTypeBindings.nodes_are_nodes InNodes.
   destruct st; try (discriminate Shape).
   exact (Nodes s f (NutCoreValidIfTypeBindings.NutCoreValidIfTypeBindings.nodes_member _ InNodes)). }
 have [canon CanonRun]:=NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success.
 exact (NutCorePayloadObligations.NutCorePayloadObligations.actual_node_explicit sink body types canon Member CanonInitial CanonNodes CanonRun).
Qed.
Print Assumptions settle_keeps_initial_types.
Print Assumptions actual_complete_type_table.
End CSRReplayCompleteTypeWitness.
