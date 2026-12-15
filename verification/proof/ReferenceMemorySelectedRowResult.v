From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceMemorySelectedRow ReferenceMemorySelectedRowMapping.
Module ReferenceMemorySelectedRowResult.
Local Definition ordinary_memory_word (word:bits):Prop:=
 exists d,List.In d DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors /\
 andB(low 32 word)(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask d)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal d.
Section Actual.
Context {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem memory_valid_selected_row :
 (is_zero(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false \/
 is_zero(Store.acc 8781%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false) ->
 exists d,List.In d DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors /\
 andB (low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))
 (ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask d)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal d.
Proof.
 intros Active.
 destruct(ReferenceMemorySelectedRow.ReferenceMemorySelectedRow.active_class_exists view Active) as [r [RM Class]].
 have Match:=ReferenceMemorySelectedRow.ReferenceMemorySelectedRow.active_class_matches view r RM Class.
 destruct(ReferenceMemorySelectedRowMapping.ReferenceMemorySelectedRowMapping.reference_row_has_dut r RM) as [d [DM [Mask Literal]]].
 exists d. split;[exact DM|].
 rewrite -Mask -Literal. exact Match.
Qed.
Theorem memory_valid_raw_ordinary :
 (is_zero(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false \/
 is_zero(Store.acc 8781%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false) ->
 ordinary_memory_word
 (Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Active.
 destruct(memory_valid_selected_row Active) as [d [Member Match]].
 have Word:=ReferenceMemoryInstructionActive.ReferenceMemoryInstructionActive.memory_valid_instruction_input view Active.
 have Size:=ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view.
 rewrite Word in Match. rewrite low_low in Match;last exact Logic.eq_refl.
 exists d. exact(conj Member Match).
Qed.
End Actual.
Print Assumptions memory_valid_selected_row.
Print Assumptions memory_valid_raw_ordinary.
End ReferenceMemorySelectedRowResult.
