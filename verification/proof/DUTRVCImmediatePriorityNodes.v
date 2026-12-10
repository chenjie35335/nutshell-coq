From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates ReferenceAddPathTypeMembers OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ActualRegisterLane DUTRawRegisterIndexBindings.
Module DUTRVCImmediatePriorityNodes.
Definition all_nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_11062;lo_module_0_stmt_11061;lo_module_0_stmt_11060;lo_module_0_stmt_11059;lo_module_0_stmt_11058;lo_module_0_stmt_11057;lo_module_0_stmt_11056;lo_module_0_stmt_11055;lo_module_0_stmt_11054;lo_module_0_stmt_11053;lo_module_0_stmt_11052;lo_module_0_stmt_11051;lo_module_0_stmt_11050;lo_module_0_stmt_11049;lo_module_0_stmt_11048;lo_module_0_stmt_11047;lo_module_0_stmt_11046;lo_module_0_stmt_11045;lo_module_0_stmt_11044;lo_module_0_stmt_11043;lo_module_0_stmt_11042;lo_module_0_stmt_11041;lo_module_0_stmt_11040;lo_module_0_stmt_11039;lo_module_0_stmt_11038;lo_module_0_stmt_11037;lo_module_0_stmt_11036;lo_module_0_stmt_11035;lo_module_0_stmt_11034;lo_module_0_stmt_11033;lo_module_0_stmt_11032;lo_module_0_stmt_11031;lo_module_0_stmt_11030;lo_module_0_stmt_12609;lo_module_0_stmt_12608;lo_module_0_stmt_12607;lo_module_0_stmt_12606;lo_module_0_stmt_12605;lo_module_0_stmt_12604;lo_module_0_stmt_12603;lo_module_0_stmt_12602;lo_module_0_stmt_12601;lo_module_0_stmt_12600;lo_module_0_stmt_12599;lo_module_0_stmt_12598;lo_module_0_stmt_12597;lo_module_0_stmt_12596;lo_module_0_stmt_12595;lo_module_0_stmt_12594;lo_module_0_stmt_12593;lo_module_0_stmt_12592;lo_module_0_stmt_12591;lo_module_0_stmt_12590;lo_module_0_stmt_12589;lo_module_0_stmt_12588;lo_module_0_stmt_12587;lo_module_0_stmt_12586;lo_module_0_stmt_12585;lo_module_0_stmt_12584;lo_module_0_stmt_12583;lo_module_0_stmt_12582;lo_module_0_stmt_12581;lo_module_0_stmt_12580;lo_module_0_stmt_12579;lo_module_0_stmt_12578;lo_module_0_stmt_12577].
Definition locations : seq (nat*nat) := [::(86,54);(86,53);(86,52);(86,51);(86,50);(86,49);(86,48);(86,47);(86,46);(86,45);(86,44);(86,43);(86,42);(86,41);(86,40);(86,39);(86,38);(86,37);(86,36);(86,35);(86,34);(86,33);(86,32);(86,31);(86,30);(86,29);(86,28);(86,27);(86,26);(86,25);(86,24);(86,23);(86,22);(98,65);(98,64);(98,63);(98,62);(98,61);(98,60);(98,59);(98,58);(98,57);(98,56);(98,55);(98,54);(98,53);(98,52);(98,51);(98,50);(98,49);(98,48);(98,47);(98,46);(98,45);(98,44);(98,43);(98,42);(98,41);(98,40);(98,39);(98,38);(98,37);(98,36);(98,35);(98,34);(98,33)].
Definition source_at (pos:nat*nat) := nth (@Sskip VarOrder.T) (segment_source_table pos.1) pos.2.
Definition position_valid (pos:nat*nat) := (pos.2 < size (segment_source_table pos.1)) && type_source_has_leaf pos.1 segment_source_tree.
Lemma actual_rows : all_nodes = map source_at locations.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all position_valid locations=true.
Proof. vm_compute. reflexivity. Qed.
Lemma nodes_only : all (fun st=>match st with Snode _ _=>true | _=>false end) all_nodes=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Lemma statement_member st : List.In st all_nodes -> List.In st lo_module_0_stmts.
Proof.
 rewrite actual_rows. intro Member. apply List.in_map_iff in Member as [position [Equal Member]]. subst st.
 have Valid:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ positions_valid Member.
 move/andP:Valid=>[Bound Has]. rewrite <-segment_source_denote.
 apply (type_source_leaf_inclusion segment_source_table segment_source_tree position.1 Has).
 exact (type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma node_equation {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink body :
 List.In (@Snode VarOrder.T sink body) all_nodes ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) sink body.
Proof.
 intro Member. apply ActualFlatEdgeView.ActualFlatEdgeView.view_nodes.
 apply OriginalALUAssertion.snode_is_pending. exact (statement_member _ Member).
Qed.
Lemma node_equations {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (fun st=>match st with Snode sink body=>
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) sink body | _=>False end) all_nodes.
Proof.
 apply List.Forall_forall. intros st Member.
 have Kind:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ nodes_only Member.
 destruct st; try discriminate Kind. apply node_equation. exact Member.
Qed.
Print Assumptions node_equations.
End DUTRVCImmediatePriorityNodes.
