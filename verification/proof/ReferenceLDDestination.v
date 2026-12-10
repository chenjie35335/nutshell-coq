From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceRFStandardDestination LoadSelectedLDRecordedInstruction LoadReceiptLDOffsetPrefix ReferenceInstructionNormalization.
Module ReferenceLDDestination.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module N:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.
Module NB:=ReferenceInstructionNormalizationBindings.ReferenceInstructionNormalizationBindings.
Module S:=ReferenceRFStandardSources.ReferenceRFStandardSources.
Module D:=ReferenceBitwiseDestination.ReferenceBitwiseDestination.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Lemma ld_row_member:List.In(S.Branch 34749%num 28347%num 34751%num(Some 34750%num)11 7(237,89))D.rows.
Proof. unfold D.rows;do 37 right;left;reflexivity. Qed.
Theorem actual_field {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 is_zero(Store.acc 28347%num(A.lane_store view))=false ->
 Store.acc 15936%num(A.lane_store view)=extract 11 7(Store.acc 9773%num(A.lane_store view)).
Proof.
 move=>Selected.
 have Pattern:=LoadReceiptLDOffsetPrefix.LoadReceiptLDOffsetPrefix.selected_ld_pattern view Selected.
 have Low:=MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.normal_low_two 3 _ (erefl true)Pattern.
 have Valid:=LoadRFWriteCompatibility.LoadRFWriteCompatibility.checker_active view Selected.
 have Unblocked:=LoadSelectedLDRecordedInstruction.LoadSelectedLDRecordedInstruction.selected_unblocked view Selected.
 have Decode:=N.actual_decode view.
 change(Store.acc 14936%num(A.lane_store view)=if is_zero(Store.acc 9772%num(A.lane_store view))then zeros 32 else if N.blocked(A.lane_store view)then from_nat 32 19 else Store.acc 9773%num(A.lane_store view))in Decode.
 rewrite Valid Unblocked in Decode.
 have RawType:=N.wire_type view 9773%num(Fuint 32)ltac:(unfold NB.wires;left;reflexivity).
 have Raw:=A.lane_reference_connection view 9773%num 8901%num 32
  ltac:(apply NB.pending;unfold NB.statements;do 14 right;left;reflexivity)RawType.
 have Width:size(Store.acc 9773%num(A.lane_store view))= 32 by rewrite Raw P.fit_uint_low size_low.
 have Instruction:Store.acc 14936%num(A.lane_store view)=low 32(Store.acc 9773%num(A.lane_store view)).
 { rewrite Decode -{1}Width low_size. reflexivity. }
 apply(ReferenceRFStandardDestination.ReferenceRFStandardDestination.actual_field view Low Valid Instruction).
 exists(S.Branch 34749%num 28347%num 34751%num(Some 34750%num)11 7(237,89)).
 split;first exact ld_row_member. exact Selected.
Qed.
Print Assumptions actual_field.
End ReferenceLDDestination.
