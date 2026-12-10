From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates ReferenceAddPathTypeMembers OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ActualRegisterLane QueuePacketMux CSRExceptionQueueSelectionBindings.
Module CSRExceptionQueueIssueBindings.
Import CSRExceptionQueueSelectionBindings.CSRExceptionQueueSelectionBindings.
Definition alias field : VarOrder.T := nth (1251%num) [::(1251%num);(1253%num);(1255%num);(1257%num);(1259%num);(1261%num);(1263%num);(1265%num);(1267%num);(1269%num);(1271%num);(1273%num);(1275%num);(1277%num);(1279%num);(1281%num)] field.
Definition wire field : VarOrder.T := nth (1252%num) [::(1252%num);(1254%num);(1256%num);(1258%num);(1260%num);(1262%num);(1264%num);(1266%num);(1268%num);(1270%num);(1272%num);(1274%num);(1276%num);(1278%num);(1280%num);(1282%num)] field.
Definition issue field : VarOrder.T := nth (8121%num) [::(8121%num);(8122%num);(8123%num);(8124%num);(8125%num);(8126%num);(8127%num);(8128%num);(8129%num);(8130%num);(8131%num);(8132%num);(8133%num);(8134%num);(8135%num);(8136%num)] field.
Definition statements field : seq LoCircuit.LoCircuit.stmt := [::
 @Snode VarOrder.T (alias field) (@Eref VarOrder.T (output field));
 @Sfcnct VarOrder.T (wire field) (@Eref VarOrder.T (alias field));
 @Sfcnct VarOrder.T (issue field) (@Eref VarOrder.T (wire field))].
Definition positions := [::[::64438;64582;56372];[::64437;64581;56371];[::64436;64580;56370];[::64435;64579;56369];[::64434;64578;56368];[::64433;64577;56367];[::64432;64576;56366];[::64431;64575;56365];[::64430;64574;56364];[::64429;64573;56363];[::64428;64572;56362];[::64427;64571;56361];[::64426;64570;56360];[::64425;64569;56359];[::64424;64568;56358];[::64423;64567;56357]].
Lemma actual_rows : map statements fields = map (map source_at) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all (all source_position_valid) positions=true.
Proof. vm_compute. reflexivity. Qed.
Definition typed_fields : seq (VarOrder.T * fgtyp) :=
 flatten (map (fun field => [::(wire field,Fuint (width field));(issue field,Fuint (width field))]) fields).
Lemma initial_types : all OX_T.wire_initial_check typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames : all (fun kv=>all (OX_X.type_node_outside kv.1) lo_module_0_stmts) typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_filters : all (fun field => all x0_pending_filter (statements field)) fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts OX_C.reg_ids OX_C.type_env TE.vtyp.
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
Print Assumptions field_type.
Print Assumptions statement_pending.
End CSRExceptionQueueIssueBindings.
