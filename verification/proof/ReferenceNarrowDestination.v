From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceNarrowLoadOperandSum LoadSelectedNarrowRecordedInstruction DUTLoadFormatGuards ReferenceRFStandardDestination ReferenceInstructionNormalization.
Module ReferenceNarrowDestination.










Definition selected_row(kind:DUTLoadFormatGuards.DUTLoadFormatGuards.kind):=match kind with
|DUTLoadFormatGuards.DUTLoadFormatGuards.SignedByte=>ReferenceRFStandardSources.ReferenceRFStandardSources.Branch 34796%num 32400%num 34799%num(Some 34798%num)11 7(237,65)
|DUTLoadFormatGuards.DUTLoadFormatGuards.SignedHalf=>ReferenceRFStandardSources.ReferenceRFStandardSources.Branch 34794%num 32041%num 34797%num(Some 34796%num)11 7(237,66)
|DUTLoadFormatGuards.DUTLoadFormatGuards.SignedWord=>ReferenceRFStandardSources.ReferenceRFStandardSources.Branch 34792%num 31682%num 34795%num(Some 34794%num)11 7(237,67)
|DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedByte=>ReferenceRFStandardSources.ReferenceRFStandardSources.Branch 34790%num 31377%num 34793%num(Some 34792%num)11 7(237,68)
|DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedHalf=>ReferenceRFStandardSources.ReferenceRFStandardSources.Branch 34788%num 31021%num 34791%num(Some 34790%num)11 7(237,69)
|DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedWord=>ReferenceRFStandardSources.ReferenceRFStandardSources.Branch 34750%num 28704%num 34753%num(Some 34752%num)11 7(237,88) end.
Lemma row_member kind:List.In(selected_row kind)ReferenceBitwiseDestination.ReferenceBitwiseDestination.rows.
Proof. destruct kind;unfold ReferenceBitwiseDestination.ReferenceBitwiseDestination.rows,selected_row;repeat(first[left;reflexivity|right]). Qed.
Theorem actual_field(kind:DUTLoadFormatGuards.DUTLoadFormatGuards.kind) {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc(ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.guard kind)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Selected.
 have Pattern:=ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.selected_pattern view kind Selected.
 have Low:=MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.normal_low_two(DUTLoadFormatGuards.DUTLoadFormatGuards.code kind)_(ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.code_bound kind)Pattern.
 have Valid:=LoadSelectedNarrowRecordedInstruction.LoadSelectedNarrowRecordedInstruction.checker_active kind view Selected.
 have Unblocked:=LoadSelectedNarrowRecordedInstruction.LoadSelectedNarrowRecordedInstruction.selected_unblocked kind view Selected.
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
 exists(selected_row kind).
 split;first exact(row_member kind). destruct kind;exact Selected.
Qed.
Print Assumptions actual_field.
End ReferenceNarrowDestination.
