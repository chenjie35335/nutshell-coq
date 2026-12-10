From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceMemoryInstructionView ReferenceRFStandardSourceLeaves.
Module ReferencePlainZeroRaw.
Theorem normalized_fields {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 extract 1 0(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true] ->
 extract 11 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=zeros 5 ->
 low 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true] /\
 extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=zeros 5.
Proof.
 move=>Valid LowTwo Zero.
 rewrite(ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape view)Valid.
 case:(is_zero(Store.acc 41233%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - vm_compute. split;reflexivity.
 - rewrite(low_low _ (Logic.eq_refl true:2<=32))(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32 _ Logic.eq_refl)Zero.
   rewrite (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero 1) in LowTwo.
   exact(conj LowTwo Logic.eq_refl).
Qed.
Print Assumptions normalized_fields.
End ReferencePlainZeroRaw.
