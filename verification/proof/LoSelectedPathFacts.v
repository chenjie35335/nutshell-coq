From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTAdd64Cone OriginalX0Assertion LoSelectedPath.
Definition selected_edge_types te e : Prop := match e with
| RefNode _ source => TE.vtyp source te = Fuint 64
| RefConnection sink _ => TE.vtyp sink te = Fuint 64
| MuxNode _ _ lhs rhs _ => TE.vtyp lhs te = Fuint 64 /\ TE.vtyp rhs te = Fuint 64 end.
Definition selected_edge_equation choices phase path te store e : Prop :=
 match edge_statement e with
 | Snode sink body => firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink body
 | Sfcnct sink body => OX_X.final_connection_equation choices phase path te store sink body
 | _ => False end.
Definition selected_edge_condition choices phase path te store e : Prop := match e with
| MuxNode sink cond _ _ selected =>
 firrtl.LoFormalExpr.LoFormalExpr.formal_value_at choices phase path (firrtl.LoFormalExpr.LoFormalExpr.NodeBody sink) [::0%nat] cond store te = Some [::selected]
| _ => True end.
Lemma selected_edge_ready_from_facts choices phase path te store e :
 selected_edge_types te e -> selected_edge_equation choices phase path te store e ->
 selected_edge_condition choices phase path te store e -> edge_ready choices phase path te store e.
Proof. destruct e; cbn [selected_edge_types selected_edge_equation selected_edge_condition edge_statement edge_ready]; tauto. Qed.
Lemma selected_path_ready_from_facts choices phase path te store edges :
 List.Forall (selected_edge_types te) edges ->
 List.Forall (selected_edge_equation choices phase path te store) edges ->
 List.Forall (selected_edge_condition choices phase path te store) edges ->
 List.Forall (edge_ready choices phase path te store) edges.
Proof.
 move=> Types Equations Conditions. apply List.Forall_forall. move=> edge Member.
 apply selected_edge_ready_from_facts.
 - exact (proj1 (List.Forall_forall _ _) Types edge Member).
 - exact (proj1 (List.Forall_forall _ _) Equations edge Member).
 - exact (proj1 (List.Forall_forall _ _) Conditions edge Member).
Qed.
Print Assumptions selected_path_ready_from_facts.
