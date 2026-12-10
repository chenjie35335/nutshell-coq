From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel TypeFlowCertificates NutCoreValidIfTypeTable.
Module NutCorePayloadObligations.
Module C := LoCircuit.LoCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module Q := LoFormalNodeEquations.LoFormalNodeEquations.
Module T := NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.
Lemma invalid_free_explicit body te : F.invalid_free body = true ->
 F.explicit_invalid_payload_types body te = true.
Proof.
 induction body; cbn; intros Free; try reflexivity; try discriminate;
 try (apply IHbody; exact Free).
 - move/andP: Free => [Left Right]. rewrite (IHbody1 Left) (IHbody2 Right). reflexivity.
 - move/andP: Free => [Pair Right]. move/andP: Pair => [Cond Left].
   rewrite (IHbody1 Cond) (IHbody2 Left) (IHbody3 Right). reflexivity.
Qed.
Lemma invalid_free_has_validif body : F.invalid_free body = ~~ T.has_validif body.
Proof.
 induction body; cbn; try reflexivity;
 rewrite ?IHbody ?IHbody1 ?IHbody2 ?IHbody3; rewrite ?negb_or; reflexivity.
Qed.
Definition connection_payload_free (st : C.stmt) :=
 match st with Sfcnct _ body => F.invalid_free body | _ => true end.
Lemma actual_connections_payload_free : all connection_payload_free lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts T.targets T.nodes T.initial_table T.canonical_result.
Theorem actual_connection_explicit sink body te :
 List.In (@Sfcnct VarOrder.T sink body) lo_module_0_stmts ->
 F.explicit_invalid_payload_types body te = true.
Proof.
 intro Member. apply invalid_free_explicit.
 exact (Q.all_list_member _ _ _ _ actual_connections_payload_free Member).
Qed.
Theorem actual_node_explicit sink body actual table :
 List.In (@Snode VarOrder.T sink body) lo_module_0_stmts ->
 type_table_agrees T.initial_table actual ->
 List.Forall (type_node_equation actual) T.nodes ->
 T.canonical_result = Some table ->
 F.explicit_invalid_payload_types body actual = true.
Proof.
 intros Member Initial Equations Run.
 destruct (T.has_validif body) eqn:Has.
 - apply (T.actual_payloads_explicit actual table sink body Initial Equations Run).
   rewrite <- T.all_actual_validif_nodes.
   apply List.filter_In. split; [exact Member|exact Has].
 - apply invalid_free_explicit. rewrite invalid_free_has_validif Has. reflexivity.
Qed.
(* All actual nodes/connections are covered. Type-table agreement and actual
   node equations are explicit obligations; no reachable-store claim follows. *)
Theorem actual_node_or_connection_explicit st actual table :
 List.In st lo_module_0_stmts ->
 type_table_agrees T.initial_table actual ->
 List.Forall (type_node_equation actual) T.nodes ->
 T.canonical_result = Some table ->
 match st with Snode _ body | Sfcnct _ body =>
 F.explicit_invalid_payload_types body actual = true | _ => True end.
Proof.
 intros Member Initial Equations Run. destruct st; try exact I.
 - eapply actual_node_explicit; eassumption.
 - eapply actual_connection_explicit; eassumption.
Qed.
Print Assumptions actual_connections_payload_free.
Print Assumptions actual_node_or_connection_explicit.
End NutCorePayloadObligations.
