From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates ReferenceAddPathTypeMembers OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ActualRegisterLane QueuePacketMux.
Module DUTQueueBranchIndexSelectionBindings.
Definition fields := iota 0 2.
Definition width field := nth 64 [::4;64] field.
Definition register0 field : VarOrder.T := nth (974%num) [::872%num;812%num] field.
Definition source field slot : VarOrder.T := N.sub (register0 field) (N.of_nat (165*slot)).
Definition node0 field : VarOrder.T := nth (2056%num) [::2158%num;2218%num] field.
Definition output field : VarOrder.T := nth (1466%num) [::1500%num;1520%num] field.
Definition statements field : seq LoCircuit.LoCircuit.stmt := [::
 @Snode VarOrder.T (node0 field) (@Evalidif VarOrder.T (QueuePacketMux.QueuePacketMux.test (312%num) 0) (@Eref VarOrder.T (source field 0)));
 @Snode VarOrder.T (N.sub (node0 field) 1) (@Emux VarOrder.T (QueuePacketMux.QueuePacketMux.test (312%num) 1) (@Eref VarOrder.T (source field 1)) (@Eref VarOrder.T (node0 field)));
 @Snode VarOrder.T (N.sub (node0 field) 2) (@Emux VarOrder.T (QueuePacketMux.QueuePacketMux.test (312%num) 2) (@Eref VarOrder.T (source field 2)) (@Eref VarOrder.T (N.sub (node0 field) 1)));
 @Snode VarOrder.T (output field) (@Emux VarOrder.T (QueuePacketMux.QueuePacketMux.test (312%num) 3) (@Eref VarOrder.T (source field 3)) (@Eref VarOrder.T (N.sub (node0 field) 2)))].
Definition positions := [::[::63421;63422;63423;63424];[::63341;63342;63343;63344]].
Definition source_at (position:nat) := nth (@Sskip VarOrder.T)
 (segment_source_table (Nat.div position 128)) (Nat.modulo position 128).
Definition source_position_valid (position:nat) :=
 (Nat.modulo position 128 < size (segment_source_table (Nat.div position 128))) &&
 type_source_has_leaf (Nat.div position 128) segment_source_tree.
Lemma actual_rows : map statements fields = map (map source_at) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all (all source_position_valid) positions=true.
Proof. vm_compute. reflexivity. Qed.
Definition typed_fields : seq (VarOrder.T * fgtyp) := (312%num,Fuint 2) ::
 flatten (map (fun field => map (fun slot => (source field slot,Fuint (width field))) (iota 0 4)) fields).
Lemma initial_types : all OX_T.wire_initial_check typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames : all (fun kv=>all (OX_X.type_node_outside kv.1) lo_module_0_stmts) typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts OX_C.pending OX_C.reg_ids OX_C.type_env TE.vtyp.
Lemma field_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier typ :
 List.In (identifier,typ) typed_fields ->
 TE.vtyp identifier (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=> Member.
 have Initial:=OX_N.all_list_member _ _ _ _ initial_types Member.
 have Outside:=OX_N.all_list_member _ _ _ _ type_frames Member.
 cbn [OX_T.wire_initial_check] in Initial. move/eqP:Initial=>Initial.
 exact (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view identifier typ Initial Outside).
Qed.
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
Lemma node_pending field sink body : List.In field fields -> List.In (@Snode VarOrder.T sink body) (statements field) ->
 List.In (@Snode VarOrder.T sink body) (OX_C.pending lo_module_0_stmts).
Proof.
 intros Field Node. apply OriginalALUAssertion.snode_is_pending.
 have Row : List.In (statements field) (map statements fields) by exact (List.in_map _ _ _ Field).
 exact ((proj1 (List.Forall_forall _ _) ((proj1 (List.Forall_forall _ _) rows_in_model) _ Row)) _ Node).
Qed.
Print Assumptions actual_rows.
Print Assumptions field_type.
Print Assumptions node_pending.
End DUTQueueBranchIndexSelectionBindings.
