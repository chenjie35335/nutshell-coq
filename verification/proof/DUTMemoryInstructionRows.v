From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTMemoryInstructionRowsBindings DecoderMaskSelectedLow DUTMemoryFunctionSelectedInput.
Module DUTMemoryInstructionRows.




Lemma row_for_memory_pair selected_guard selected_tag :
 List.In(selected_guard,selected_tag) DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.memory_rows ->
 exists row,List.In row NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors /\ NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.guard_id row=selected_guard /\ NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.function_tag row=selected_tag.
Proof.
 intros Member. rewrite -NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.memory_row_table in Member.
 apply List.in_map_iff in Member as [row [Equal RowMember]].
 exists row. split; first exact RowMember.
 split; [exact(f_equal (@fst VarOrder.T nat) Equal)|exact(f_equal (@snd VarOrder.T nat) Equal)].
Qed.
Section Actual.
Context {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem selected_mask32 row : List.In row NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors ->
 is_zero(Store.acc(NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.guard_id row)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 andB (low 32(Store.acc 48390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))
 (zext(32-NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.mask_width row)(NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.mask_bits row))=zext(32-NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.literal_width row)(NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.literal_bits row).
Proof.
 intros Member Selected.
 have Facts:=(proj1(List.Forall_forall _ _) NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors_facts) row Member.
 have SourceType:=NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.wire_type choices phase previous inputs states view _ _ (@NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.source_member row Facts).
 have MaskNode:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.mask_id row)
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T(NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.source_id row))(@Econst VarOrder.T(Fuint(NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.mask_width row))(NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.mask_bits row)))
 ltac:(apply(NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selector_node_pending row);first exact Member;cbn[NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selector_nodes List.In];tauto).
 have CompareNode:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.guard_id row)
 (@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint(NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.literal_width row))(NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.literal_bits row))(@Eref VarOrder.T(NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.mask_id row)))
 ltac:(apply(NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selector_node_pending row);first exact Member;cbn[NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selector_nodes List.In];tauto).
 have Match:=DecoderMaskSelectedLow.DecoderMaskSelectedLow.selected_mask_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)
 (NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.mask_id row)(NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.guard_id row)(NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.source_id row) 64 32 (NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.mask_width row)(NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.mask_bits row)(NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.literal_width row)(NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.literal_bits row)
 Logic.eq_refl (@NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.mask_bound row Facts)(@NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.mask_size row Facts)(@NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.literal_bound row Facts)(@NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.literal_size row Facts) SourceType MaskNode CompareNode Selected.
 rewrite (@NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.source_identifier row Facts) (@NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.mask_project row Facts) (@NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.literal_project row Facts) in Match.
 exact Match.
Qed.
Theorem input_selected_instruction :
 low 7(Store.acc 48390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))<>from_nat 7 47 ->
 firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 1 ->
 exists row,List.In row NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors /\
 is_zero(Store.acc(NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.guard_id row)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 3346%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 7(NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.function_tag row) /\
 andB (low 32(Store.acc 48390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))
 (zext(32-NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.mask_width row)(NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.mask_bits row))=zext(32-NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.literal_width row)(NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.literal_bits row).
Proof.
 intros Different FU.
 have [selected_guard [selected_tag [Member [Active Value]]]]:=DUTMemoryFunctionSelectedInput.DUTMemoryFunctionSelectedInput.input_lsu_selected_row view Different FU.
 have [row [RowMember [Guard Tag]]]:=row_for_memory_pair selected_guard selected_tag Member.
 have Selected:is_zero(Store.acc(NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.guard_id row)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Guard.
 exists row. split; first exact RowMember.
 split; first exact Selected.
 split; first by rewrite Tag.
 exact(selected_mask32 row RowMember Selected).
Qed.
End Actual.
Print Assumptions selected_mask32.
Print Assumptions input_selected_instruction.
End DUTMemoryInstructionRows.
