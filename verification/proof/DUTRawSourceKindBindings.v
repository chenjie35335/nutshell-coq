From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates ReferenceAddPathTypeMembers OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ActualRegisterLane.
Module DUTRawSourceKindBindings.
Definition nodes : seq LoCircuit.LoCircuit.stmt := [::].
Definition connections : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_15496;lo_module_0_stmt_13363;lo_module_0_stmt_11754;lo_module_0_stmt_15497;lo_module_0_stmt_13364;lo_module_0_stmt_11755;lo_module_0_stmt_15552;lo_module_0_stmt_13419;lo_module_0_stmt_13301;lo_module_0_stmt_15553;lo_module_0_stmt_13420;lo_module_0_stmt_13302].
Definition locations := [::(121,8);(104,51);(91,106);(121,9);(104,52);(91,107);(121,64);(104,107);(103,117);(121,65);(104,108);(103,118)].
Definition source_at (pos:nat*nat) := nth (@Sskip VarOrder.T) (segment_source_table pos.1) pos.2.
Definition position_valid (pos:nat*nat) := (pos.2 < size (segment_source_table pos.1)) && type_source_has_leaf pos.1 segment_source_tree.
Lemma actual_rows : nodes ++ connections = map source_at locations.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all position_valid locations=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_filters : all x0_pending_filter (nodes ++ connections)=true.
Proof. vm_compute. reflexivity. Qed.
Definition typed_fields : seq (VarOrder.T*fgtyp) := [::(3349%num,Fuint 1);(46671%num,Fuint 1);(48465%num,Fuint 1);(3348%num,Fuint 1);(46670%num,Fuint 1);(48464%num,Fuint 1);(2921%num,Fuint 1);(46615%num,Fuint 1);(48409%num,Fuint 1);(2919%num,Fuint 1);(46614%num,Fuint 1);(48408%num,Fuint 1)].
Lemma initial_types : all X0TypeEnvironment.X0TypeEnvironment.wire_initial_check typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames : all (fun kv=>all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) lo_module_0_stmts) typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma field_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier typ :
 List.In (identifier,typ) typed_fields -> TE.vtyp identifier (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 intro Member.
 have Initial:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types Member.
 have Outside:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_frames Member.
 cbn [X0TypeEnvironment.X0TypeEnvironment.wire_initial_check] in Initial. move/eqP:Initial=>Initial.
 exact (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view identifier typ Initial Outside).
Qed.
Lemma statement_member st : List.In st (nodes ++ connections) -> List.In st lo_module_0_stmts.
Proof.
 rewrite actual_rows. intro Member.
 apply List.in_map_iff in Member as [position [Equal Member]]. subst st.
 have Valid:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ positions_valid Member.
 move/andP:Valid=>[Bound Has]. rewrite <-segment_source_denote.
 apply (type_source_leaf_inclusion segment_source_table segment_source_tree position.1 Has).
 exact (type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma statement_pending st : List.In st (nodes ++ connections) -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 intro Member. have Full:=statement_member st Member.
 have Kept:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ pending_filters Member.
 unfold LoCircuit.LoCircuit.pending. apply List.filter_In. exact (conj Full Kept).
Qed.
Print Assumptions field_type.
Print Assumptions statement_pending.
End DUTRawSourceKindBindings.
