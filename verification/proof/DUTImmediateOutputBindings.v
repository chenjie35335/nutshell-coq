From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates ReferenceAddPathTypeMembers OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ActualRegisterLane.
Module DUTImmediateOutputBindings.
Definition fields := iota 0 6.
Definition width (_:nat) := 64.
Definition source field : VarOrder.T := nth (0%num) [::46656%num;48450%num;49900%num;46600%num;48394%num;48514%num] field.
Definition source_at position := nth (@Sskip VarOrder.T) (segment_source_table (Nat.div position 128)) (Nat.modulo position 128).
Definition source_position_valid position := (Nat.modulo position 128 < size (segment_source_table (Nat.div position 128))) && type_source_has_leaf (Nat.div position 128) segment_source_tree.
Definition capture field : VarOrder.T := nth (0%num) [::3333%num;46656%num;48450%num;2891%num;46600%num;48394%num] field.
Definition statements field : seq LoCircuit.LoCircuit.stmt := [::
 @Sfcnct VarOrder.T (capture field) (@Eref VarOrder.T (source field))].
Definition positions := [::[::15511];[::13378];[::11769];[::15567];[::13434];[::13316]].
Lemma actual_rows : map statements fields = map (map source_at) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all (all source_position_valid) positions=true.
Proof. vm_compute. reflexivity. Qed.
Definition typed_fields : seq (VarOrder.T*fgtyp) := map (fun field=>(capture field,Fuint (width field))) fields.
Lemma initial_types : all OX_T.wire_initial_check typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames : all (fun kv=>all (OX_X.type_node_outside kv.1) lo_module_0_stmts) typed_fields=true.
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
 (Store.acc (source field) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Field.

 apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
 - apply (statement_pending field); [exact Field|left;reflexivity].
 - have Member:List.In (capture field,Fuint (width field)) typed_fields.
   { unfold typed_fields. exact (List.in_map _ _ _ Field). }
   have Initial:=OX_N.all_list_member _ _ _ _ initial_types Member.
   have Outside:=OX_N.all_list_member _ _ _ _ type_frames Member.
   cbn [OX_T.wire_initial_check] in Initial. move/eqP:Initial=>Initial.
   exact (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view _ _ Initial Outside).
Qed.
Print Assumptions actual_capture_input.
End DUTImmediateOutputBindings.
