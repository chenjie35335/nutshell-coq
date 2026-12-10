From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTMemoryInstructionRowsBindings DecoderMaskSelectedLow DUTMemoryFunctionSelectedInput.
Module DUTMemoryInstructionRows.
Module B:=DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Lemma row_for_memory_pair selected_guard selected_tag :
 List.In(selected_guard,selected_tag) DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.memory_rows ->
 exists row,List.In row B.selectors /\ B.guard_id row=selected_guard /\ B.function_tag row=selected_tag.
Proof.
 intros Member. rewrite -B.memory_row_table in Member.
 apply List.in_map_iff in Member as [row [Equal RowMember]].
 exists row. split; first exact RowMember.
 split; [exact(f_equal (@fst VarOrder.T nat) Equal)|exact(f_equal (@snd VarOrder.T nat) Equal)].
Qed.
Section Actual.
Context {choices phase previous inputs states} (view:V.edge_view choices phase previous inputs states).
Theorem selected_mask32 row : List.In row B.selectors ->
 is_zero(Store.acc(B.guard_id row)(L.lane_store view))=false ->
 andB (low 32(Store.acc 48390%num(L.lane_store view)))
 (zext(32-B.mask_width row)(B.mask_bits row))=zext(32-B.literal_width row)(B.literal_bits row).
Proof.
 intros Member Selected.
 have Facts:=(proj1(List.Forall_forall _ _) B.selectors_facts) row Member.
 have SourceType:=B.wire_type choices phase previous inputs states view _ _ (@B.source_member row Facts).
 have MaskNode:=V.view_nodes view (B.mask_id row)
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T(B.source_id row))(@Econst VarOrder.T(Fuint(B.mask_width row))(B.mask_bits row)))
 ltac:(apply(B.selector_node_pending row);first exact Member;cbn[B.selector_nodes List.In];tauto).
 have CompareNode:=V.view_nodes view (B.guard_id row)
 (@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint(B.literal_width row))(B.literal_bits row))(@Eref VarOrder.T(B.mask_id row)))
 ltac:(apply(B.selector_node_pending row);first exact Member;cbn[B.selector_nodes List.In];tauto).
 have Match:=DecoderMaskSelectedLow.DecoderMaskSelectedLow.selected_mask_low choices phase [::] (V.view_types view) (L.lane_store view)
 (B.mask_id row)(B.guard_id row)(B.source_id row) 64 32 (B.mask_width row)(B.mask_bits row)(B.literal_width row)(B.literal_bits row)
 Logic.eq_refl (@B.mask_bound row Facts)(@B.mask_size row Facts)(@B.literal_bound row Facts)(@B.literal_size row Facts) SourceType MaskNode CompareNode Selected.
 rewrite (@B.source_identifier row Facts) (@B.mask_project row Facts) (@B.literal_project row Facts) in Match.
 exact Match.
Qed.
Theorem input_selected_instruction :
 low 7(Store.acc 48390%num(L.lane_store view))<>from_nat 7 47 ->
 C.fit(Fuint 3)(Store.acc 3347%num(L.lane_store view))=from_nat 3 1 ->
 exists row,List.In row B.selectors /\
 is_zero(Store.acc(B.guard_id row)(L.lane_store view))=false /\
 C.fit(Fuint 7)(Store.acc 3346%num(L.lane_store view))=from_nat 7(B.function_tag row) /\
 andB (low 32(Store.acc 48390%num(L.lane_store view)))
 (zext(32-B.mask_width row)(B.mask_bits row))=zext(32-B.literal_width row)(B.literal_bits row).
Proof.
 intros Different FU.
 have [selected_guard [selected_tag [Member [Active Value]]]]:=DUTMemoryFunctionSelectedInput.DUTMemoryFunctionSelectedInput.input_lsu_selected_row view Different FU.
 have [row [RowMember [Guard Tag]]]:=row_for_memory_pair selected_guard selected_tag Member.
 have Selected:is_zero(Store.acc(B.guard_id row)(L.lane_store view))=false by rewrite Guard.
 exists row. split; first exact RowMember.
 split; first exact Selected.
 split; first by rewrite Tag.
 exact(selected_mask32 row RowMember Selected).
Qed.
End Actual.
Print Assumptions selected_mask32.
Print Assumptions input_selected_instruction.
End DUTMemoryInstructionRows.
