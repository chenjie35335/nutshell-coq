From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts TypeFlowCertificates ALUEncodingCone RFWriteCone ReferenceAddPathTypeMembers ReferenceFetchFrontierTypes NutCoreSegmentCertificates ActualFlatEdgeView.
Module FBV := ActualFlatEdgeView.ActualFlatEdgeView.
Module FBN := LoFormalNodeEquations.LoFormalNodeEquations.
Definition fetch_bypass_nodes : seq AC.stmt := [::lo_module_0_stmt_22944;lo_module_0_stmt_22945;lo_module_0_stmt_22946].
Definition fetch_node_equation choices phase path te store st := match st with
 | Snode sink body => FBN.final_node_equation choices phase path te store sink body
 | _ => False end.
Theorem fetch_bypass_from_node_equations choices phase path te store :
 List.Forall (fetch_node_equation choices phase path te store) fetch_bypass_nodes ->
 Store.acc (34920%num) store = [::false] ->
 TE.vtyp (41233%num) te = Fuint 1 /\ Store.acc (41233%num) store = [::true].
Proof.
 move=> Equations Disabled.
 inversion Equations as [|a0 l0 E0 Tail0]; subst.
 inversion Tail0 as [|a1 l1 E1 Tail1]; subst.
 inversion Tail1 as [|a2 l2 E2 Tail2]; subst.
 have [T0 V0] := alu_node_equation_legacy choices phase path te store _ _ E0 Logic.eq_refl.
 have [T1 V1] := alu_node_equation_legacy choices phase path te store _ _ E1 Logic.eq_refl.
 have [T2 V2] := alu_node_equation_legacy choices phase path te store _ _ E2 Logic.eq_refl.
 cbn [lo_module_0_stmt_22944 lo_module_0_stmt_22945 lo_module_0_stmt_22946 AL.type_of_fexpr] in T0,T1,T2,V0,V1,V2.
 rewrite T0 in T1. rewrite T1 in T2. split; first exact T2.
 rewrite RFWriteCone.RFWriteCone.value_mux in V1.
 cbn [AL.type_of_fexpr] in V1.
 rewrite T0 !alu_value_ref Disabled in V1. cbn in V1.
 rewrite alu_value_ref T1 in V2. rewrite V2 V1. reflexivity.
Qed.
Print Assumptions fetch_bypass_from_node_equations.

Definition fetch_bypass_positions : seq (nat*nat) := [::(179,32);(179,33);(179,34)].
Lemma fetch_bypass_position_certificate :
 map (fun pos => nth (@Sskip VarOrder.T) (segment_source_table pos.1) pos.2) fetch_bypass_positions = fetch_bypass_nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma fetch_bypass_position_valid :
 all (fun pos => (pos.2 < size (segment_source_table pos.1)) && type_source_has_leaf pos.1 segment_source_tree) fetch_bypass_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fetch_bypass_node_member statement : List.In statement fetch_bypass_nodes -> List.In statement lo_module_0_stmts.
Proof.
 rewrite <- fetch_bypass_position_certificate. move=> Member.
 apply List.in_map_iff in Member as [position [Equal Position]]. subst statement.
 have Valid := TFN.all_list_member _ _ _ position fetch_bypass_position_valid Position.
 move/andP: Valid => [Bound Has]. rewrite <- segment_source_denote.
 apply (type_source_leaf_inclusion segment_source_table segment_source_tree position.1 Has).
 exact (type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma fetch_bypass_nodes_tag : all (fun st => match st with Snode _ _ => true | _ => false end) fetch_bypass_nodes = true.
Proof. reflexivity. Qed.
Theorem reference_fetch_vm_disabled_in_view choices phase previous inputs states
 (view:FBV.edge_view choices phase previous inputs states) :
 Store.acc (34920%num) (FBV.C.current_values (FBV.view_state view)) = [::false] ->
 TE.vtyp (41233%num) (FBV.view_types view) = Fuint 1 /\
 Store.acc (41233%num) (FBV.C.current_values (FBV.view_state view)) = [::true].
Proof.
 apply (fetch_bypass_from_node_equations choices phase [::] (FBV.view_types view) (FBV.C.current_values (FBV.view_state view))). apply List.Forall_forall. move=> statement Member.
 have Flag := TFN.all_list_member _ _ _ statement fetch_bypass_nodes_tag Member.
 destruct statement; try discriminate.
 apply (FBV.view_nodes view). apply type_source_snode_pending.
 exact (fetch_bypass_node_member _ Member).
Qed.
Print Assumptions reference_fetch_vm_disabled_in_view.

Definition fetch_mmode_nodes : seq AC.stmt := [::lo_module_0_stmt_22793;lo_module_0_stmt_22794;lo_module_0_stmt_22795;lo_module_0_stmt_22796;lo_module_0_stmt_22797;lo_module_0_stmt_22798].
Theorem fetch_mmode_disables_vm choices phase path te store :
 List.Forall (fetch_node_equation choices phase path te store) fetch_mmode_nodes ->
 TE.vtyp (9626%num) te = Fuint 2 -> Store.acc (9626%num) store = [::true;true] ->
 Store.acc (34920%num) store = [::false].
Proof.
 move=> Equations PrivType PrivValue.
 inversion Equations as [|a0 l0 E0 Tail0]; subst.
 inversion Tail0 as [|a1 l1 E1 Tail1]; subst.
 inversion Tail1 as [|a2 l2 E2 Tail2]; subst.
 inversion Tail2 as [|a3 l3 E3 Tail3]; subst.
 inversion Tail3 as [|a4 l4 E4 Tail4]; subst.
 inversion Tail4 as [|a5 l5 E5 Tail5]; subst.
 have [T0 V0] := alu_node_equation_legacy choices phase path te store _ _ E0 Logic.eq_refl.
 have [T1 V1] := alu_node_equation_legacy choices phase path te store _ _ E1 Logic.eq_refl.
 have [T2 V2] := alu_node_equation_legacy choices phase path te store _ _ E2 Logic.eq_refl.
 have [T3 V3] := alu_node_equation_legacy choices phase path te store _ _ E3 Logic.eq_refl.
 have [T4 V4] := alu_node_equation_legacy choices phase path te store _ _ E4 Logic.eq_refl.
 have [T5 V5] := alu_node_equation_legacy choices phase path te store _ _ E5 Logic.eq_refl.
 cbn [lo_module_0_stmt_22793 lo_module_0_stmt_22794 lo_module_0_stmt_22795 lo_module_0_stmt_22796 lo_module_0_stmt_22797 lo_module_0_stmt_22798 AL.type_of_fexpr] in T0,T1,T2,T3,T4,T5,V0,V1,V2,V3,V4,V5.
 rewrite T0 in T1. rewrite PrivType in T3.
 rewrite alu_value_ref PrivType PrivValue in V3. cbn in V3.
 rewrite !value_binary in V2,V4,V5.
 cbn [AL.type_of_fexpr] in V2,V4,V5.
 rewrite T1 !alu_value_ref !alu_value_literal in V2.
 rewrite T3 !alu_value_ref !alu_value_literal V3 in V4. cbn in V4.
 rewrite T2 T4 !alu_value_ref V4 V2 in V5.
 cbn [AL.ebinop_op AL.binop_bcmp] in V5.
 match type of V5 with context [?a == ?b] => destruct (a == b) in V5 end; exact V5.
Qed.
Print Assumptions fetch_mmode_disables_vm.

Definition fetch_mmode_positions : seq (nat*nat) := [::(178,9);(178,10);(178,11);(178,12);(178,13);(178,14)].
Lemma fetch_mmode_position_certificate :
 map (fun pos => nth (@Sskip VarOrder.T) (segment_source_table pos.1) pos.2) fetch_mmode_positions = fetch_mmode_nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma fetch_mmode_position_valid :
 all (fun pos => (pos.2 < size (segment_source_table pos.1)) && type_source_has_leaf pos.1 segment_source_tree) fetch_mmode_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fetch_mmode_node_member statement : List.In statement fetch_mmode_nodes -> List.In statement lo_module_0_stmts.
Proof.
 rewrite <- fetch_mmode_position_certificate. move=> Member.
 apply List.in_map_iff in Member as [position [Equal Position]]. subst statement.
 have Valid := TFN.all_list_member _ _ _ position fetch_mmode_position_valid Position.
 move/andP: Valid => [Bound Has]. rewrite <- segment_source_denote.
 apply (type_source_leaf_inclusion segment_source_table segment_source_tree position.1 Has).
 exact (type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma fetch_mmode_nodes_tag : all (fun st => match st with Snode _ _ => true | _ => false end) fetch_mmode_nodes = true.
Proof. reflexivity. Qed.
Theorem reference_fetch_mmode_in_view choices phase previous inputs states
 (view:FBV.edge_view choices phase previous inputs states) :
 TE.vtyp (9626%num) (FBV.view_types view) = Fuint 2 ->
 Store.acc (9626%num) (FBV.C.current_values (FBV.view_state view)) = [::true;true] ->
 TE.vtyp (41233%num) (FBV.view_types view) = Fuint 1 /\
 Store.acc (41233%num) (FBV.C.current_values (FBV.view_state view)) = [::true].
Proof.
 move=> PrivType PrivValue. apply (reference_fetch_vm_disabled_in_view choices phase previous inputs states view).
 apply (fetch_mmode_disables_vm choices phase [::] (FBV.view_types view) (FBV.C.current_values (FBV.view_state view))); [|exact PrivType|exact PrivValue].
 apply List.Forall_forall. move=> statement Member.
 have Flag := TFN.all_list_member _ _ _ statement fetch_mmode_nodes_tag Member.
 destruct statement; try discriminate.
 apply (FBV.view_nodes view). apply type_source_snode_pending.
 exact (fetch_mmode_node_member _ Member).
Qed.
Print Assumptions reference_fetch_mmode_in_view.

Corollary reference_fetch_mmode_value_in_view choices phase previous inputs states
 (view:FBV.edge_view choices phase previous inputs states) :
 Store.acc (9626%num) (FBV.C.current_values (FBV.view_state view)) = [::true;true] ->
 TE.vtyp (41233%num) (FBV.view_types view) = Fuint 1 /\
 Store.acc (41233%num) (FBV.C.current_values (FBV.view_state view)) = [::true].
Proof.
 apply (reference_fetch_mmode_in_view choices phase previous inputs states view).
 have Facts := reference_fetch_frontier_types_in_view choices phase previous inputs states view.
 exact (proj1 (List.Forall_forall _ _) Facts (9626%num,Fuint 2) (or_introl Logic.eq_refl)).
Qed.
Print Assumptions reference_fetch_mmode_value_in_view.
