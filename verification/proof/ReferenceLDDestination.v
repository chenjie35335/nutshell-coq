From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceRFStandardDestination LoadSelectedLDRecordedInstruction LoadReceiptLDOffsetPrefix ReferenceInstructionNormalization.
Module ReferenceLDDestination.







Lemma ld_row_member:List.In(ReferenceRFStandardSources.ReferenceRFStandardSources.Branch 34749%num 28347%num 34751%num(Some 34750%num)11 7(237,89))ReferenceBitwiseDestination.ReferenceBitwiseDestination.rows.
Proof. unfold ReferenceBitwiseDestination.ReferenceBitwiseDestination.rows;do 37 right;left;reflexivity. Qed.
Theorem actual_field {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 28347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Selected.
 have Pattern:=LoadReceiptLDOffsetPrefix.LoadReceiptLDOffsetPrefix.selected_ld_pattern view Selected.
 have Low:=MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.normal_low_two 3 _ (erefl true)Pattern.
 have Valid:=LoadRFWriteCompatibility.LoadRFWriteCompatibility.checker_active view Selected.
 have Unblocked:=LoadSelectedLDRecordedInstruction.LoadSelectedLDRecordedInstruction.selected_unblocked view Selected.
 have Decode:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode view.
 change(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=if is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 32 else if ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(ActualRegisterLane.ActualRegisterLane.lane_store view)then from_nat 32 19 else Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))in Decode.
 rewrite Valid Unblocked in Decode.
 have RawType:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.wire_type view 9773%num(Fuint 32)ltac:(unfold ReferenceInstructionNormalizationBindings.ReferenceInstructionNormalizationBindings.wires;left;reflexivity).
 have Raw:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 9773%num 8901%num 32
  ltac:(apply ReferenceInstructionNormalizationBindings.ReferenceInstructionNormalizationBindings.pending;unfold ReferenceInstructionNormalizationBindings.ReferenceInstructionNormalizationBindings.statements;do 14 right;left;reflexivity)RawType.
 have Width:size(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 32 by rewrite Raw ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Instruction:Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=low 32(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { rewrite Decode -{1}Width low_size. reflexivity. }
 apply(ReferenceRFStandardDestination.ReferenceRFStandardDestination.actual_field view Low Valid Instruction).
 exists(ReferenceRFStandardSources.ReferenceRFStandardSources.Branch 34749%num 28347%num 34751%num(Some 34750%num)11 7(237,89)).
 split;first exact ld_row_member. exact Selected.
Qed.
Print Assumptions actual_field.
End ReferenceLDDestination.
