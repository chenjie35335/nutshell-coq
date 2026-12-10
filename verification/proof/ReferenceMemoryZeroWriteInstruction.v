From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceStoreByteValid ReferenceMemoryForwardValidMask ReferenceMemoryWidthFromMask DecoderMaskProjection.
Module ReferenceMemoryZeroWriteInstruction.
Definition sb_pattern word:=andB(low 32 word)(from_nat 32 28799)=from_nat 32 35.
Definition sb_descriptor:=DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.Build_selector 50731%num 51244%num 48390%num 15(from_nat 15 28799)6(from_nat 6 35)8.
Lemma sb_descriptor_member:List.In sb_descriptor DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors.
Proof. do 5 right. left. reflexivity. Qed.
Lemma sb_mask:ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask sb_descriptor=from_nat 32 28799.
Proof. vm_compute. reflexivity. Qed.
Lemma sb_literal:ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal sb_descriptor=from_nat 32 35.
Proof. vm_compute. reflexivity. Qed.
Lemma sb_low_two word:sb_pattern word ->low 2 word=[::true;true].
Proof.
 move=> Pattern. have Low:=f_equal(low 2)Pattern.
 rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB(low_low word(erefl true:2<=32))in Low.
 have Mask:low 2(from_nat 32 28799)=ones 2 by reflexivity.
 have Literal:low 2(from_nat 32 35)=[::true;true]by reflexivity.
 have And:=andB1(low 2 word). rewrite size_low in And.
 rewrite Mask Literal And in Low. exact Low.
Qed.
Definition store_rows:=take 8 ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors.
Lemma take_member(A:Type)n(xs:seq A)x:List.In x(take n xs)->List.In x xs.
Proof. revert xs. induction n;destruct xs;cbn;intro Member;try contradiction. destruct Member as[Same|Member];[left;exact Same|right;exact(IHn _ Member)]. Qed.
Lemma other_width_certificate:all(fun r=>(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r==30795%num)||(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.reference_width r!=8))store_rows=true.
Proof. vm_compute. reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem sb_guard:sb_pattern(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))->Store.acc 30795%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=> Pattern.
 have Match:andB(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row.
 { change(andB(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(zext(32-15)(from_nat 15 28799))=zext(32-6)(from_nat 6 35)).
   rewrite ReferenceStoreByteValid.ReferenceStoreByteValid.padded_mask ReferenceStoreByteValid.ReferenceStoreByteValid.padded_literal. exact Pattern. }
 exact(ReferenceMemoryForwardValidMask.ReferenceMemoryForwardValidMask.actual_mask_guard view ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row_member Match).
Qed.
Theorem other_store_guard_zero r:
 sb_pattern(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))->List.In r store_rows ->ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r<>30795%num ->
 is_zero(Store.acc(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=> Pattern Member Other.
 have RM:List.In r ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors:=take_member _ _ _ _ Member.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ other_width_certificate Member.
 have Different:ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.reference_width r<>ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selected_width sb_descriptor.
 { change(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.reference_width r<>8). move=> Same. move/orP:Check=>[/eqP Bad|Bad];[exact(Other Bad)|]. rewrite Same eqxx in Bad. discriminate Bad. }
 have Match:andB(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask sb_descriptor)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal sb_descriptor by rewrite sb_mask sb_literal.
 exact(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.wrong_width_guard_zero view sb_descriptor r sb_descriptor_member RM Different Match).
Qed.
End Actual.
Print Assumptions sb_guard.
Print Assumptions other_store_guard_zero.
End ReferenceMemoryZeroWriteInstruction.
