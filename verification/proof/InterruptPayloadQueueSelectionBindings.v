(* Metadata bundle: fields0..11 are real intrVec11..0; fields12..15 retain exceptionVec3..0 as unused spare lanes. Transport uses the original SAME queue origin/EXFunctionHistory, never a new alignment map. *)
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates ReferenceAddPathTypeMembers OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ActualRegisterLane QueuePacketMux.
Module InterruptPayloadQueueSelectionBindings.
Definition fields := iota 0 16.
Definition width (field:nat) := 1.
Definition register0 field : VarOrder.T := nth (875%num) [::(875%num);(878%num);(881%num);(884%num);(887%num);(890%num);(893%num);(896%num);(899%num);(902%num);(905%num);(908%num);(947%num);(950%num);(953%num);(956%num)] field.
Definition source field slot : VarOrder.T := N.sub (register0 field) (N.of_nat (165*slot)).
Definition node0 field : VarOrder.T := nth (2122%num) [::(2122%num);(2125%num);(2128%num);(2131%num);(2134%num);(2137%num);(2140%num);(2143%num);(2146%num);(2149%num);(2152%num);(2155%num);(2110%num);(2113%num);(2116%num);(2119%num)] field.
Definition output field : VarOrder.T := nth (1488%num) [::(1488%num);(1489%num);(1490%num);(1491%num);(1492%num);(1493%num);(1494%num);(1495%num);(1496%num);(1497%num);(1498%num);(1499%num);(1484%num);(1485%num);(1486%num);(1487%num)] field.
Definition statements field : seq LoCircuit.LoCircuit.stmt := [::
 @Snode VarOrder.T (node0 field) (@Evalidif VarOrder.T (QueuePacketMux.QueuePacketMux.test (312%num) 0) (@Eref VarOrder.T (source field 0)));
 @Snode VarOrder.T (N.sub (node0 field) 1) (@Emux VarOrder.T (QueuePacketMux.QueuePacketMux.test (312%num) 1) (@Eref VarOrder.T (source field 1)) (@Eref VarOrder.T (node0 field)));
 @Snode VarOrder.T (N.sub (node0 field) 2) (@Emux VarOrder.T (QueuePacketMux.QueuePacketMux.test (312%num) 2) (@Eref VarOrder.T (source field 2)) (@Eref VarOrder.T (N.sub (node0 field) 1)));
 @Snode VarOrder.T (output field) (@Emux VarOrder.T (QueuePacketMux.QueuePacketMux.test (312%num) 3) (@Eref VarOrder.T (source field 3)) (@Eref VarOrder.T (N.sub (node0 field) 2)))].
Definition positions := [::[::63469;63470;63471;63472];[::63465;63466;63467;63468];[::63461;63462;63463;63464];[::63457;63458;63459;63460];[::63453;63454;63455;63456];[::63449;63450;63451;63452];[::63445;63446;63447;63448];[::63441;63442;63443;63444];[::63437;63438;63439;63440];[::63433;63434;63435;63436];[::63429;63430;63431;63432];[::63425;63426;63427;63428];[::63485;63486;63487;63488];[::63481;63482;63483;63484];[::63477;63478;63479;63480];[::63473;63474;63475;63476]].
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
End InterruptPayloadQueueSelectionBindings.
