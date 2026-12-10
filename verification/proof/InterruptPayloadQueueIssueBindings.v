(* Metadata bundle: fields0..11 are real intrVec11..0; fields12..15 retain exceptionVec3..0 as unused spare lanes. Transport uses the original SAME queue origin/EXFunctionHistory, never a new alignment map. *)
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates ReferenceAddPathTypeMembers OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ActualRegisterLane QueuePacketMux InterruptPayloadQueueSelectionBindings.
Module InterruptPayloadQueueIssueBindings.
Import InterruptPayloadQueueSelectionBindings.InterruptPayloadQueueSelectionBindings.
Definition alias field : VarOrder.T := nth (1227%num) [::(1227%num);(1229%num);(1231%num);(1233%num);(1235%num);(1237%num);(1239%num);(1241%num);(1243%num);(1245%num);(1247%num);(1249%num);(1275%num);(1277%num);(1279%num);(1281%num)] field.
Definition wire field : VarOrder.T := nth (1228%num) [::(1228%num);(1230%num);(1232%num);(1234%num);(1236%num);(1238%num);(1240%num);(1242%num);(1244%num);(1246%num);(1248%num);(1250%num);(1276%num);(1278%num);(1280%num);(1282%num)] field.
Definition issue field : VarOrder.T := nth (8109%num) [::(8109%num);(8110%num);(8111%num);(8112%num);(8113%num);(8114%num);(8115%num);(8116%num);(8117%num);(8118%num);(8119%num);(8120%num);(8133%num);(8134%num);(8135%num);(8136%num)] field.
Definition statements field : seq LoCircuit.LoCircuit.stmt := [::
 @Snode VarOrder.T (alias field) (@Eref VarOrder.T (output field));
 @Sfcnct VarOrder.T (wire field) (@Eref VarOrder.T (alias field));
 @Sfcnct VarOrder.T (issue field) (@Eref VarOrder.T (wire field))].
Definition positions := [::[::64422;64594;56384];[::64421;64593;56383];[::64420;64592;56382];[::64419;64591;56381];[::64418;64590;56380];[::64417;64589;56379];[::64416;64588;56378];[::64415;64587;56377];[::64414;64586;56376];[::64413;64585;56375];[::64412;64584;56374];[::64411;64583;56373];[::64426;64570;56360];[::64425;64569;56359];[::64424;64568;56358];[::64423;64567;56357]].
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
End InterruptPayloadQueueIssueBindings.
