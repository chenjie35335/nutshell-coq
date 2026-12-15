From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import TypeFlowCertificates ReferenceAddPathTypes ReferenceAddPathTypeMembers
 ReferenceAddPathFrontier ActualFlatEdgeView LoSelectedPath LoSelectedPathFacts ReferenceADDOutputPath.

Definition selected_edge_type_identifiers edge : seq VarOrder.T := match edge with
 | RefNode _ source => [::source]
 | RefConnection sink _ => [::sink]
 | MuxNode _ _ lhs rhs _ => [::lhs;rhs] end.
Lemma selected_edge_types_from_identifiers actual edge :
 (forall identifier, List.In identifier (selected_edge_type_identifiers edge) -> TE.vtyp identifier actual = Fuint 64) ->
 selected_edge_types actual edge.
Proof.
 destruct edge as [sink source|sink source|sink cond lhs rhs selected]; cbn [selected_edge_type_identifiers selected_edge_types]; move=> Typed.
 - exact (Typed source (or_introl Logic.eq_refl)).
 - exact (Typed sink (or_introl Logic.eq_refl)).
 - split; [exact (Typed lhs (or_introl Logic.eq_refl))|exact (Typed rhs (or_intror (or_introl Logic.eq_refl)))].
Qed.
Lemma covered_selected_edges_types actual targets edges :
 all (fun edge => all (fun identifier => identifier \in targets) (selected_edge_type_identifiers edge)) edges = true ->
 (forall identifier, List.In identifier targets -> TE.vtyp identifier actual = Fuint 64) ->
 List.Forall (selected_edge_types actual) edges.
Proof.
 move=> Covered Types. apply List.Forall_forall. move=> edge Member.
 have EdgeCovered := TFN.all_list_member _ _ _ edge Covered Member.
 apply selected_edge_types_from_identifiers. move=> identifier Identifier.
 apply Types. apply TFN.mem_to_list_in.
 exact (TFN.all_list_member _ _ _ identifier EdgeCovered Identifier).
Qed.
Lemma reference_add_selected_type_coverage :
 all (fun edge => all (fun identifier => identifier \in reference_add_type_targets)
 (selected_edge_type_identifiers edge)) reference_add_output_edges = true.
Proof. vm_compute. reflexivity. Qed.

(* One explicit actual view: no independently existential type map is used. *)
Theorem reference_add_path_types_in_view choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (selected_edge_types (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)) reference_add_output_edges.
Proof.
 apply (covered_selected_edges_types (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) reference_add_type_targets reference_add_output_edges).
 - exact reference_add_selected_type_coverage.
 - apply (reference_add_types_from_formal_node_equations choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
   + exact (reference_add_frontier_types_in_view choices phase previous inputs states view).
   + exact (reference_add_type_equations_in_view choices phase previous inputs states view).
Qed.
Theorem reference_add_carry65_in_view choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (33904%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 65.
Proof.
 apply (reference_add_carry65_from_formal_node_equations choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
 - exact (reference_add_frontier_types_in_view choices phase previous inputs states view).
 - exact (reference_add_type_equations_in_view choices phase previous inputs states view).
Qed.
Print Assumptions reference_add_selected_type_coverage.
Print Assumptions reference_add_path_types_in_view.
Print Assumptions reference_add_carry65_in_view.
