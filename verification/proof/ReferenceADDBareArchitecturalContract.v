From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts TypeFlowCertificates ALUEncodingCone RFWriteCone ReferenceAddPathTypeMembers ReferenceFetchFrontierTypes NutCoreSegmentCertificates ActualFlatEdgeView
 ReferenceFetchBypass OriginalX0Assertion ReferenceADDInstructionView ReferenceAddRSView ReferenceADDCurrentRFArithmetic ALUWritebackPipelineContracts.
Module BA := ActualFlatEdgeView.ActualFlatEdgeView.

(* Architectural SATP is observed through its actual UInt64 fit.  This
   definition imposes only mode=0, not a zero ASID or PPN.  No privilege-mode
   assumption is required for this bare-mode theorem. *)
Definition reference_satp_bare store :=
 AC.fit (Fuint 4) (extract 63 60
   (AC.fit (Fuint 64) (Store.acc (9650%num) store))) = from_nat 4 0.
Definition bare_satp_alias_nodes : seq AC.stmt :=
 [::lo_module_0_stmt_22791;lo_module_0_stmt_22792].
Definition bare_satp_alias_positions : seq (nat*nat) := [::(178,7);(178,8)].
Lemma bare_satp_alias_certificate :
 map (fun pos => nth (@Sskip VarOrder.T) (segment_source_table pos.1) pos.2)
 bare_satp_alias_positions = bare_satp_alias_nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma bare_satp_alias_position_valid :
 all (fun pos => (pos.2 < size (segment_source_table pos.1)) &&
 type_source_has_leaf pos.1 segment_source_tree) bare_satp_alias_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma bare_satp_alias_member statement : List.In statement bare_satp_alias_nodes ->
 List.In statement lo_module_0_stmts.
Proof.
 rewrite <- bare_satp_alias_certificate. move=> Member.
 apply List.in_map_iff in Member as [position [Equal Position]]. subst statement.
 have Valid := TFN.all_list_member _ _ _ position bare_satp_alias_position_valid Position.
 move/andP: Valid => [Bound Has]. rewrite <- segment_source_denote.
 apply (type_source_leaf_inclusion segment_source_table segment_source_tree position.1 Has).
 exact (type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Local Opaque lo_module_0_stmts AC.pending AC.reg_ids AC.type_env TE.vtyp.
Theorem reference_satp_alias_in_view choices phase previous inputs states
 (view:BA.edge_view choices phase previous inputs states) :
 TE.vtyp (35012%num) (BA.view_types view) = Fuint 64 /\
 Store.acc (35012%num) (BA.C.current_values (BA.view_state view)) =
 AC.fit (Fuint 64) (Store.acc (9650%num) (BA.C.current_values (BA.view_state view))).
Proof.
 have Facts := reference_fetch_frontier_types_in_view choices phase previous inputs states view.
 have SatpType : TE.vtyp (9650%num) (BA.view_types view) = Fuint 64.
 { exact (proj1 (List.Forall_forall _ _) Facts (9650%num,Fuint 64)
     (or_intror (or_introl Logic.eq_refl))). }
 have N0 := BA.view_nodes view (14638%num) (@Eref VarOrder.T (9650%num))
   (type_source_snode_pending _ _ _ (bare_satp_alias_member lo_module_0_stmt_22791
     (or_introl Logic.eq_refl))).
 have N1 := BA.view_nodes view (35012%num) (@Eref VarOrder.T (14638%num))
   (type_source_snode_pending _ _ _ (bare_satp_alias_member lo_module_0_stmt_22792
     (or_intror (or_introl Logic.eq_refl)))).
 have [T0 V0] := alu_node_equation_legacy choices phase [::] (BA.view_types view)
   (BA.C.current_values (BA.view_state view)) _ _ N0 Logic.eq_refl.
 have [T1 V1] := alu_node_equation_legacy choices phase [::] (BA.view_types view)
   (BA.C.current_values (BA.view_state view)) _ _ N1 Logic.eq_refl.
 cbn [AL.type_of_fexpr] in T0,T1,V0,V1.
 rewrite SatpType in T0,V0. rewrite T0 in T1,V1.
 split; first exact T1.
 rewrite !alu_value_ref in V0,V1.
 by rewrite V1 V0 ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Print Assumptions reference_satp_alias_in_view.
Theorem fetch_bare_disables_vm choices phase path te store :
 List.Forall (fetch_node_equation choices phase path te store) fetch_mmode_nodes ->
 TE.vtyp (9626%num) te = Fuint 2 ->
 TE.vtyp (35012%num) te = Fuint 64 ->
 AC.fit (Fuint 4) (extract 63 60 (Store.acc (35012%num) store)) = from_nat 4 0 ->
 Store.acc (34920%num) store = [::false].
Proof.
 move=> Equations PrivType SatpType Bare.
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
 change (Store.acc (41362%num) store = AC.fit (Fuint 4)
   (extract 63 60 (Store.acc (35012%num) store))) in V0.
 rewrite Bare in V0.
 rewrite alu_value_ref T0 V0 in V1.
 change (Store.acc (41361%num) store = from_nat 4 0) in V1.
 rewrite !value_binary in V2,V4,V5.
 cbn [AL.type_of_fexpr] in V2,V4,V5.
 rewrite T1 !alu_value_ref !alu_value_literal V1 in V2.
 change (Store.acc (41360%num) store = [::false]) in V2.
 rewrite T3 !alu_value_ref !alu_value_literal in V4.
 rewrite T2 T4 !alu_value_ref V2 V4 in V5.
 cbn [AL.ebinop_op AL.binop_bcmp] in V5.
 first [exact V5 |
   match type of V5 with context [ltB ?a ?b] =>
     destruct (ltB a b) in V5; exact V5
   end].
Qed.
Print Assumptions fetch_bare_disables_vm.

Theorem reference_fetch_bare_value_in_view choices phase previous inputs states
 (view:BA.edge_view choices phase previous inputs states) :
 reference_satp_bare (BA.C.current_values (BA.view_state view)) ->
 TE.vtyp (41233%num) (BA.view_types view) = Fuint 1 /\
 Store.acc (41233%num) (BA.C.current_values (BA.view_state view)) = [::true].
Proof.
 move=> Bare. apply (reference_fetch_vm_disabled_in_view choices phase previous inputs states view).
 have [SatpType SatpValue] := reference_satp_alias_in_view choices phase previous inputs states view.
 have Facts := reference_fetch_frontier_types_in_view choices phase previous inputs states view.
 have PrivType := proj1 (List.Forall_forall _ _) Facts (9626%num,Fuint 2)
   (or_introl Logic.eq_refl).
 apply (fetch_bare_disables_vm choices phase [::] (BA.view_types view)
   (BA.C.current_values (BA.view_state view))); [|exact PrivType|exact SatpType|].
 - apply List.Forall_forall. move=> statement Member.
   have Flag := TFN.all_list_member _ _ _ statement fetch_mmode_nodes_tag Member.
   destruct statement; try discriminate.
   apply (BA.view_nodes view). apply type_source_snode_pending.
   exact (fetch_mmode_node_member _ Member).
 - rewrite SatpValue. exact Bare.
Qed.
Print Assumptions reference_fetch_bare_value_in_view.

(* This is the successful ADD result for bare translation. S/U Sv39
   translation failure instead selects a NOP and raises instructionPageFault;
   its PC/CSR/trap effects require a separate proof and are not discarded. *)
Theorem reference_add_bare_current_rf choices phase previous sample states
 (view:BA.edge_view choices phase previous sample states) :
 OX_R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample false = Some states ->
 let store := BA.C.current_values (BA.view_state view) in
 Store.acc (9773%num) store = from_nat 32 3211443 ->
 Store.acc (9772%num) store = [::true] ->
 reference_satp_bare store ->
 to_Zpos (Store.acc (9113%num) store) =
 ((to_Zpos (Store.acc (9759%num) store) + to_Zpos (Store.acc (9757%num) store)) mod 2^64)%Z.
Proof.
 cbn zeta. move=> Run Instruction Valid Bare.
 have [_ Accept] := reference_fetch_bare_value_in_view choices phase previous sample states view Bare.
 have Internal := reference_add_instruction_in_view choices phase previous sample states view Instruction Valid Accept.
 have [LeftType [LeftIndex [RightType RightIndex]]] := reference_add_rs_in_view choices phase previous sample states view Internal Valid.
 exact (reference_add_current_rf_arithmetic choices phase previous sample states view Run Instruction Valid Accept LeftType LeftIndex RightType RightIndex).
Qed.
Print Assumptions reference_add_bare_current_rf.
