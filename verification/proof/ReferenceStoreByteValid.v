From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceMemoryValidBoolean ReferenceMemoryWidthFromMask DecoderMaskSelectedLow.
Module ReferenceStoreByteValid.
Lemma byte_selected store : is_zero(Store.acc 30795%num store)=false ->
 ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.store_selected store=true.
Proof.
 intro Guard. unfold ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.store_selected,ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.StoreBits.bit_14685,ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.StoreBits.bit_23938,ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.StoreBits.bit_24581,ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.StoreBits.bit_26877,ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.StoreBits.bit_27594,ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.StoreBits.bit_28132,ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.StoreBits.bit_28131,ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.StoreBits.bit_30332,ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.StoreBits.bit_30331,ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.StoreBits.bit_30581,ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.StoreBits.bit_30580,ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.StoreBits.bit_14684.
 rewrite Guard. repeat rewrite if_same. reflexivity.
Qed.
Definition byte_row : ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selector :=
 ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.Build_selector 30795%num 40397%num 14936%num 15(from_nat 15 28799)6(from_nat 6 35)30795%num 8 None.
Lemma byte_row_member : List.In byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors.
Proof. left. reflexivity. Qed.
Lemma padded_mask : zext(32-15)(from_nat 15 28799)=from_nat 32 28799.
Proof. vm_compute. reflexivity. Qed.
Lemma padded_literal : zext(32-6)(from_nat 6 35)=from_nat 32 35.
Proof. vm_compute. reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem byte_guard_valid : is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 30795%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Checker Guard. have Equation:=ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.store_valid_characterization view.
 rewrite Checker(byte_selected _ Guard)in Equation. exact(negbTE Equation).
Qed.
Theorem byte_pattern_valid : is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 andB(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(from_nat 32 28799)=from_nat 32 35 ->
 is_zero(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Checker Pattern.
 have Mask:=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.mask_equation view byte_row byte_row_member.
 have Compare:=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.compare_equation view byte_row byte_row_member.
 have Match:andB(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(zext(32-15)(from_nat 15 28799))=zext(32-6)(from_nat 6 35) by rewrite padded_mask padded_literal.
 have Guard:=DecoderMaskSelectedLow.DecoderMaskSelectedLow.guard_from_mask_low choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)40397%num 30795%num 14936%num 32 15(from_nat 15 28799)6(from_nat 6 35)(erefl true)(erefl 15)(erefl true)(erefl 6)(ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view)Mask Compare Match.
 apply byte_guard_valid;first exact Checker. rewrite Guard. reflexivity.
Qed.
End Actual.
Print Assumptions byte_guard_valid.
Print Assumptions byte_pattern_valid.
End ReferenceStoreByteValid.
