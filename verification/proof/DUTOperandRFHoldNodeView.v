From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel TypeFlowCertificates NutCoreSegmentCertificates ReferenceAddPathTypeMembers ActualFlatEdgeView DUTAddControlView DUTOperandRFHoldConeRs1 DUTOperandRFHoldConeRs2.
Module QSV:=ActualFlatEdgeView.ActualFlatEdgeView.
Module Qrs1 := DUTOperandRFHoldConeRs1.DUTOperandRFHoldConeRs1.
Module Qrs2 := DUTOperandRFHoldConeRs2.DUTOperandRFHoldConeRs2.
Definition rs1_hold_positions : seq(nat*nat) := [::(128,18);(128,19);(128,22);(128,54);(129,2)].
Lemma rs1_hold_position_certificate : map(fun pos=>nth (@Sskip VarOrder.T)(segment_source_table pos.1)pos.2) rs1_hold_positions=Qrs1.rs1_write_cone.
Proof. vm_compute. reflexivity. Qed.
Lemma rs1_hold_position_valid : all(fun pos=>(pos.2<size(segment_source_table pos.1)) && type_source_has_leaf pos.1 segment_source_tree) rs1_hold_positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma rs1_hold_node_member st : List.In st Qrs1.rs1_write_cone -> List.In st lo_module_0_stmts.
Proof.
 rewrite <- rs1_hold_position_certificate. move=> Member.
 apply List.in_map_iff in Member as [pos [Equal Position]]. subst st.
 have Valid:=TFN.all_list_member _ _ _ pos rs1_hold_position_valid Position.
 move/andP:Valid=>[Bound Has]. rewrite <-segment_source_denote.
 apply(type_source_leaf_inclusion segment_source_table segment_source_tree pos.1 Has).
 exact(type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma rs1_hold_nodes_tag : all(fun st=>match st with Snode _ _=>true|_=>false end)Qrs1.rs1_write_cone=true.
Proof. reflexivity. Qed.
Lemma rs1_hold_nodes_in_view choices phase previous inputs states (view:QSV.edge_view choices phase previous inputs states) :
 List.Forall(Qrs1.node_equation choices phase [::](QSV.view_types view)(QSV.C.current_values(QSV.view_state view)))Qrs1.rs1_write_cone.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Flag:=TFN.all_list_member _ _ _ st rs1_hold_nodes_tag Member.
 destruct st;try discriminate.
 apply(QSV.view_nodes view). apply type_source_snode_pending. exact(rs1_hold_node_member _ Member).
Qed.
Definition rs2_hold_positions : seq(nat*nat) := [::(128,18);(128,19);(128,23);(128,55);(129,3)].
Lemma rs2_hold_position_certificate : map(fun pos=>nth (@Sskip VarOrder.T)(segment_source_table pos.1)pos.2) rs2_hold_positions=Qrs2.rs2_write_cone.
Proof. vm_compute. reflexivity. Qed.
Lemma rs2_hold_position_valid : all(fun pos=>(pos.2<size(segment_source_table pos.1)) && type_source_has_leaf pos.1 segment_source_tree) rs2_hold_positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma rs2_hold_node_member st : List.In st Qrs2.rs2_write_cone -> List.In st lo_module_0_stmts.
Proof.
 rewrite <- rs2_hold_position_certificate. move=> Member.
 apply List.in_map_iff in Member as [pos [Equal Position]]. subst st.
 have Valid:=TFN.all_list_member _ _ _ pos rs2_hold_position_valid Position.
 move/andP:Valid=>[Bound Has]. rewrite <-segment_source_denote.
 apply(type_source_leaf_inclusion segment_source_table segment_source_tree pos.1 Has).
 exact(type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma rs2_hold_nodes_tag : all(fun st=>match st with Snode _ _=>true|_=>false end)Qrs2.rs2_write_cone=true.
Proof. reflexivity. Qed.
Lemma rs2_hold_nodes_in_view choices phase previous inputs states (view:QSV.edge_view choices phase previous inputs states) :
 List.Forall(Qrs2.node_equation choices phase [::](QSV.view_types view)(QSV.C.current_values(QSV.view_state view)))Qrs2.rs2_write_cone.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Flag:=TFN.all_list_member _ _ _ st rs2_hold_nodes_tag Member.
 destruct st;try discriminate.
 apply(QSV.view_nodes view). apply type_source_snode_pending. exact(rs2_hold_node_member _ Member).
Qed.
