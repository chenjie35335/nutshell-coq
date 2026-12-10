From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates ReferenceAddPathTypeMembers OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ActualRegisterLane QueuePacketMux.
Module CSRExceptionQueueSelectionBindings.
Definition fields := iota 0 16.
Definition width (field:nat) := 1.
Definition register0 field : VarOrder.T := nth (911%num) [::(911%num);(914%num);(917%num);(920%num);(923%num);(926%num);(929%num);(932%num);(935%num);(938%num);(941%num);(944%num);(947%num);(950%num);(953%num);(956%num)] field.
Definition source field slot : VarOrder.T := N.sub (register0 field) (N.of_nat (165*slot)).
Definition node0 field : VarOrder.T := nth (2074%num) [::(2074%num);(2077%num);(2080%num);(2083%num);(2086%num);(2089%num);(2092%num);(2095%num);(2098%num);(2101%num);(2104%num);(2107%num);(2110%num);(2113%num);(2116%num);(2119%num)] field.
Definition output field : VarOrder.T := nth (1472%num) [::(1472%num);(1473%num);(1474%num);(1475%num);(1476%num);(1477%num);(1478%num);(1479%num);(1480%num);(1481%num);(1482%num);(1483%num);(1484%num);(1485%num);(1486%num);(1487%num)] field.
Definition statements field : seq LoCircuit.LoCircuit.stmt := [::
 @Snode VarOrder.T (node0 field) (@Evalidif VarOrder.T (QueuePacketMux.QueuePacketMux.test (312%num) 0) (@Eref VarOrder.T (source field 0)));
 @Snode VarOrder.T (N.sub (node0 field) 1) (@Emux VarOrder.T (QueuePacketMux.QueuePacketMux.test (312%num) 1) (@Eref VarOrder.T (source field 1)) (@Eref VarOrder.T (node0 field)));
 @Snode VarOrder.T (N.sub (node0 field) 2) (@Emux VarOrder.T (QueuePacketMux.QueuePacketMux.test (312%num) 2) (@Eref VarOrder.T (source field 2)) (@Eref VarOrder.T (N.sub (node0 field) 1)));
 @Snode VarOrder.T (output field) (@Emux VarOrder.T (QueuePacketMux.QueuePacketMux.test (312%num) 3) (@Eref VarOrder.T (source field 3)) (@Eref VarOrder.T (N.sub (node0 field) 2)))].
Definition positions := [::[::63533;63534;63535;63536];[::63529;63530;63531;63532];[::63525;63526;63527;63528];[::63521;63522;63523;63524];[::63517;63518;63519;63520];[::63513;63514;63515;63516];[::63509;63510;63511;63512];[::63505;63506;63507;63508];[::63501;63502;63503;63504];[::63497;63498;63499;63500];[::63493;63494;63495;63496];[::63489;63490;63491;63492];[::63485;63486;63487;63488];[::63481;63482;63483;63484];[::63477;63478;63479;63480];[::63473;63474;63475;63476]].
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
End CSRExceptionQueueSelectionBindings.
