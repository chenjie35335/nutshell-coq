From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel OriginalX0Assertion ActualFlatEdgeView LoSelectedPath DUTRFCheckerObservationBindings DUTRFCheckerObservationTypes DUTRFCheckerObservationMembers.
Module DUTRFCheckerObservation.



Definition required_field edge : VarOrder.T*fgtyp := match edge with
 | RefNode _ source => (source,Fuint 64)
 | RefConnection sink _ => (sink,Fuint 64)
 | MuxNode sink _ _ _ _ => (sink,Fuint 64) end.
Definition is_ref edge := match edge with MuxNode _ _ _ _ _=>false | _=>true end.
Lemma required_fields : all (fun i => all (fun edge =>
 (required_field edge \in NutProof.DUTRFCheckerObservationTypes.DUTRFCheckerObservationTypes.fields) && is_ref edge) (NutProof.DUTRFCheckerObservationBindings.DUTRFCheckerObservationBindings.path i)) NutProof.DUTRFCheckerObservationBindings.DUTRFCheckerObservationBindings.indices=true.
Proof. vm_compute. reflexivity. Qed.
Lemma mem_in (A:eqType) (x:A) xs : x \in xs -> List.In x xs.
Proof.
 induction xs as [|y ys IH]; first (rewrite in_nil; discriminate).
 rewrite in_cons. move/orP=>[/eqP Equal|Tail].
 - left. symmetry. exact Equal.
 - right. exact (IH Tail).
Qed.
Local Opaque lo_module_0_stmts OX_C.pending OX_C.reg_ids.
Lemma path_ready {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) i :
 List.In i NutProof.DUTRFCheckerObservationBindings.DUTRFCheckerObservationBindings.indices ->
 List.Forall (edge_ready choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) (NutProof.DUTRFCheckerObservationBindings.DUTRFCheckerObservationBindings.path i).
Proof.
 move=> Index. apply List.Forall_forall. move=> edge Member.
 have Checks:=OX_N.all_list_member _ _ _ _ required_fields Index.
 have Check:=OX_N.all_list_member _ _ _ _ Checks Member.
 have Pending:=DUTRFCheckerObservationMembers.DUTRFCheckerObservationMembers.path_pending i edge Index Member.
 destruct edge as [sink source|sink source|sink cond lhs rhs selected].
 - move/andP:Check=>[Field _]. cbn [required_field] in Field.
   split.
   + exact (NutProof.DUTRFCheckerObservationTypes.DUTRFCheckerObservationTypes.field_type view source (mem_in _ _ _ Field)).
   + exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink (@Eref VarOrder.T source) Pending).
 - move/andP:Check=>[Field _]. cbn [required_field] in Field.
   split.
   + exact (NutProof.DUTRFCheckerObservationTypes.DUTRFCheckerObservationTypes.field_type view sink (mem_in _ _ _ Field)).
   + exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view sink (@Eref VarOrder.T source) Pending).
 - move/andP:Check=>[_ Impossible]. discriminate Impossible.
Qed.
Theorem checker_from_bank {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) i :
 List.In i NutProof.DUTRFCheckerObservationBindings.DUTRFCheckerObservationBindings.indices ->
 Store.acc (NutProof.DUTRFCheckerObservationBindings.DUTRFCheckerObservationBindings.checker i) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.fit (Fuint 64) (Store.acc (NutProof.DUTRFCheckerObservationBindings.DUTRFCheckerObservationBindings.bank i) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 move=> Index.
 have Ready:=path_ready view i Index.
 have Connected:=(proj1 (List.Forall_forall _ _) NutProof.DUTRFCheckerObservationBindings.DUTRFCheckerObservationBindings.actual_paths_connected) i Index.
 exact (@selected_path_value choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))
 (RefConnection (NutProof.DUTRFCheckerObservationBindings.DUTRFCheckerObservationBindings.checker i) (N.of_nat (8599-2*i))) _ (NutProof.DUTRFCheckerObservationBindings.DUTRFCheckerObservationBindings.bank i) Ready Connected).
Qed.
Print Assumptions checker_from_bank.
End DUTRFCheckerObservation.
