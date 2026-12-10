From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel OriginalX0Assertion ActualFlatEdgeView LoSelectedPath DUTRFCheckerObservationBindings DUTRFCheckerObservationTypes DUTRFCheckerObservationMembers.
Module DUTRFCheckerObservation.
Module B := DUTRFCheckerObservationBindings.DUTRFCheckerObservationBindings.
Module T := DUTRFCheckerObservationTypes.DUTRFCheckerObservationTypes.
Module V := ActualFlatEdgeView.ActualFlatEdgeView.
Definition required_field edge : VarOrder.T*fgtyp := match edge with
 | RefNode _ source => (source,Fuint 64)
 | RefConnection sink _ => (sink,Fuint 64)
 | MuxNode sink _ _ _ _ => (sink,Fuint 64) end.
Definition is_ref edge := match edge with MuxNode _ _ _ _ _=>false | _=>true end.
Lemma required_fields : all (fun i => all (fun edge =>
 (required_field edge \in T.fields) && is_ref edge) (B.path i)) B.indices=true.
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
 (view:V.edge_view choices phase previous inputs states) i :
 List.In i B.indices ->
 List.Forall (edge_ready choices phase [::] (V.view_types view)
 (V.C.current_values (V.view_state view))) (B.path i).
Proof.
 move=> Index. apply List.Forall_forall. move=> edge Member.
 have Checks:=OX_N.all_list_member _ _ _ _ required_fields Index.
 have Check:=OX_N.all_list_member _ _ _ _ Checks Member.
 have Pending:=DUTRFCheckerObservationMembers.DUTRFCheckerObservationMembers.path_pending i edge Index Member.
 destruct edge as [sink source|sink source|sink cond lhs rhs selected].
 - move/andP:Check=>[Field _]. cbn [required_field] in Field.
   split.
   + exact (T.field_type view source (mem_in _ _ _ Field)).
   + exact (V.view_nodes view sink (@Eref VarOrder.T source) Pending).
 - move/andP:Check=>[Field _]. cbn [required_field] in Field.
   split.
   + exact (T.field_type view sink (mem_in _ _ _ Field)).
   + exact (V.view_connections view sink (@Eref VarOrder.T source) Pending).
 - move/andP:Check=>[_ Impossible]. discriminate Impossible.
Qed.
Theorem checker_from_bank {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) i :
 List.In i B.indices ->
 Store.acc (B.checker i) (V.C.current_values (V.view_state view))=
 V.C.fit (Fuint 64) (Store.acc (B.bank i) (V.C.current_values (V.view_state view))).
Proof.
 move=> Index.
 have Ready:=path_ready view i Index.
 have Connected:=(proj1 (List.Forall_forall _ _) B.actual_paths_connected) i Index.
 exact (@selected_path_value choices phase [::] (V.view_types view)
 (V.C.current_values (V.view_state view))
 (RefConnection (B.checker i) (N.of_nat (8599-2*i))) _ (B.bank i) Ready Connected).
Qed.
Print Assumptions checker_from_bank.
End DUTRFCheckerObservation.
