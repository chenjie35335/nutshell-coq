From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceNarrowLoadOperandSum LoadSelectedNarrowRecordedInstruction DUTLoadFormatGuards ReferenceRFStandardDestination LoadSelectedLDRecordedInstruction LoadReceiptLDOffsetPrefix ReferenceInstructionNormalization.
Module ReferenceNarrowDestination.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module N:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.
Module NB:=ReferenceInstructionNormalizationBindings.ReferenceInstructionNormalizationBindings.
Module S:=ReferenceRFStandardSources.ReferenceRFStandardSources.
Module D:=ReferenceBitwiseDestination.ReferenceBitwiseDestination.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module K:=DUTLoadFormatGuards.DUTLoadFormatGuards.
Module NS:=ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.
Module Sel:=LoadSelectedNarrowRecordedInstruction.LoadSelectedNarrowRecordedInstruction.
Definition selected_row(kind:K.kind):=match kind with
|K.SignedByte=>S.Branch 34796%num 32400%num 34799%num(Some 34798%num)11 7(237,65)
|K.SignedHalf=>S.Branch 34794%num 32041%num 34797%num(Some 34796%num)11 7(237,66)
|K.SignedWord=>S.Branch 34792%num 31682%num 34795%num(Some 34794%num)11 7(237,67)
|K.UnsignedByte=>S.Branch 34790%num 31377%num 34793%num(Some 34792%num)11 7(237,68)
|K.UnsignedHalf=>S.Branch 34788%num 31021%num 34791%num(Some 34790%num)11 7(237,69)
|K.UnsignedWord=>S.Branch 34750%num 28704%num 34753%num(Some 34752%num)11 7(237,88) end.
Lemma row_member kind:List.In(selected_row kind)D.rows.
Proof. destruct kind;unfold D.rows,selected_row;repeat(first[left;reflexivity|right]). Qed.
Theorem actual_field(kind:K.kind) {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 is_zero(Store.acc(NS.guard kind)(A.lane_store view))=false ->
 Store.acc 15936%num(A.lane_store view)=extract 11 7(Store.acc 9773%num(A.lane_store view)).
Proof.
 move=>Selected.
 have Pattern:=NS.selected_pattern view kind Selected.
 have Low:=MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.normal_low_two(K.code kind)_(NS.code_bound kind)Pattern.
 have Valid:=Sel.checker_active kind view Selected.
 have Unblocked:=Sel.selected_unblocked kind view Selected.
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
 exists(selected_row kind).
 split;first exact(row_member kind). destruct kind;exact Selected.
Qed.
Print Assumptions actual_field.
End ReferenceNarrowDestination.
