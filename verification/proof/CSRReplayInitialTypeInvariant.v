From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalNodeEquations.
From NutProof Require NutCoreModel TypeFlowCertificates NutCoreValidIfTypeTable NutCoreValidIfTypeBindings X0ConnectionEquations CSRReplayMemoryControlTypes.
Module CSRReplayInitialTypeInvariant.
Local Opaque NutCoreModel.lo_module_0_stmts.
Lemma initial_type_tables_equal :
 CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types =
 NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.initial_table.
Proof.
 unfold CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types,
  NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.initial_table.
 reflexivity.
Qed.
Local Opaque CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types
 NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.initial_table.
Theorem initial_types_reflexive : TypeFlowCertificates.type_table_agrees
 CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types
 CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types.
Proof. intros id typ Found. unfold TE.vtyp. rewrite Found. reflexivity. Qed.
Theorem actual_action_preserves_initial_types choices phase path modules memories reads child
 st store types children next_store next_types produced next_children :
 List.In st NutCoreModel.lo_module_0_stmts ->
 TypeFlowCertificates.type_table_agrees CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types types ->
 LoFormalCircuit.LoFormalCircuit.settle_action choices phase path modules memories reads child st store types children =
 Some (next_store,next_types,produced,next_children) ->
 TypeFlowCertificates.type_table_agrees CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types next_types.
Proof.
 move=>Member Agree Step id typ Found.
 have Outside : X0ConnectionEquations.X0ConnectionEquations.type_node_outside id st = true.
 { have Disjoint := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _
    NutCoreValidIfTypeBindings.NutCoreValidIfTypeBindings.initial_nodes_disjoint Member.
   destruct st; cbn [X0ConnectionEquations.X0ConnectionEquations.type_node_outside]; try reflexivity.
   apply/negP=>/eqP Equal. subst s.
   cbn [NutCoreValidIfTypeBindings.NutCoreValidIfTypeBindings.node_initial_disjoint] in Disjoint.
   rewrite <- initial_type_tables_equal in Disjoint.
   rewrite Found in Disjoint. discriminate. }
 have Frame := X0ConnectionEquations.X0ConnectionEquations.x0_settle_action_type_frame
  choices phase path modules memories reads child st store types children next_store next_types produced next_children id Step Outside.
 unfold TE.vtyp. rewrite Frame. exact (Agree id typ Found).
Qed.
Print Assumptions initial_types_reflexive.
Print Assumptions actual_action_preserves_initial_types.
End CSRReplayInitialTypeInvariant.
