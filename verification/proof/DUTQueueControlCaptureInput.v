From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates ReferenceAddPathTypeMembers OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ActualRegisterLane QueuePacketMux DUTQueueControlSelectionBindings DUTQueueControlIssueBindings DUTIssueControlContract.
Module DUTQueueControlCaptureInput.
Import DUTQueueControlSelectionBindings.DUTQueueControlSelectionBindings.
Definition capture field : VarOrder.T := nth (8332%num) [::8332%num;8333%num] field.
Definition statements field : seq LoCircuit.LoCircuit.stmt := [::
 @Sfcnct VarOrder.T (capture field) (@Eref VarOrder.T (DUTQueueControlIssueBindings.DUTQueueControlIssueBindings.issue field))].
Definition positions := [::[::16627];[::16626]].
Lemma actual_rows : map statements fields = map (map source_at) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all (all source_position_valid) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma capture_type_certificate : all (fun field=>
 (capture field,Fuint (width field)) \in DUTIssueControlTypes.dut_issue_control_type_frontier) fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_filters : all (fun field => all x0_pending_filter (statements field)) fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts OX_C.reg_ids OX_C.type_env TE.vtyp.
Lemma rows_in_model : List.Forall (fun row => List.Forall (fun st => List.In st lo_module_0_stmts) row) (map statements fields).
Proof.
 rewrite actual_rows. apply List.Forall_forall. move=> row Member.
 apply List.in_map_iff in Member as [ps [Equal Member]]. subst row.
 have Valid:=OX_N.all_list_member _ _ _ _ positions_valid Member.
 apply List.Forall_forall. move=> st Statement.
 apply List.in_map_iff in Statement as [position [Equal Position]]. subst st.
 have Good:=OX_N.all_list_member _ _ _ _ Valid Position.
 move/andP:Good=>[Bound Has]. rewrite <-segment_source_denote.
 apply (type_source_leaf_inclusion segment_source_table segment_source_tree (Nat.div position 128) Has).
 exact (type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma statement_pending field st : List.In field fields -> List.In st (statements field) ->
 List.In st (OX_C.pending lo_module_0_stmts).
Proof.
 intros Field Statement.
 have Row : List.In (statements field) (map statements fields) by exact (List.in_map _ _ _ Field).
 have Full:=((proj1 (List.Forall_forall _ _) ((proj1 (List.Forall_forall _ _) rows_in_model) _ Row)) _ Statement).
 have Filters:=OX_N.all_list_member _ _ _ _ pending_filters Field.
 have Kept:=OX_N.all_list_member _ _ _ _ Filters Statement.
 unfold OX_C.pending. apply List.filter_In. split; [exact Full|exact Kept].
Qed.
Print Assumptions actual_rows.
Print Assumptions statement_pending.
Lemma member_list (T:eqType) (x:T) xs : x \in xs -> List.In x xs.
Proof.
 elim: xs=>[|y ys IH]; first by rewrite in_nil.
 rewrite in_cons. move/orP=>[/eqP Equal|Rest].
 - subst x. left. reflexivity.
 - right. exact (IH Rest).
Qed.
Theorem actual_capture_input {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) field :
 List.In field fields ->
 Store.acc (capture field) (ActualRegisterLane.ActualRegisterLane.lane_store view)=
 LoCircuit.LoCircuit.fit (Fuint (width field))
 (Store.acc (DUTQueueControlIssueBindings.DUTQueueControlIssueBindings.issue field) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Field.
 have Typ:=OX_N.all_list_member _ _ _ _ capture_type_certificate Field.
 apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
 - apply (statement_pending field); [exact Field|left;reflexivity].
 - apply DUTIssueControlContract.DUTIssueControlContract.issue_type.
   exact (member_list _ _ _ Typ).
Qed.
Print Assumptions actual_capture_input.
End DUTQueueControlCaptureInput.
