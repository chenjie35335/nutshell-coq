From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require FrontendIMInstructionDomain ReferenceMemoryValidActiveRows ReferenceMemoryWidthFromMask DecoderMaskMismatchProjection DecoderMaskProjection ReferenceMemoryInstructionView MemoryZeroStoreInstruction MemoryOrdinaryLoadInstruction ReferenceIMLoadSelection.
Module IMReferenceMemoryOrdinarySelection.







Lemma im_low_two_certificate:
 all(fun row=>(low 2(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 row)==ones 2)&&(low 2(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 row)==ones 2))NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows=true.
Proof. vm_compute. reflexivity. Qed.
Theorem im_low_two word:NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word word ->low 2 word=ones 2.
Proof.
 move=>[row[Member Pattern]].
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ im_low_two_certificate Member.
 move/andP:Check=>[/eqP Mask /eqP Literal].
 have Low:=f_equal(low 2)Pattern.
 rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB(low_low _ (erefl true:2<=32))Mask Literal in Low.
 have And:=andB1(low 2 word). rewrite size_low in And. by rewrite And in Low.
Qed.
Definition default_row:=NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.Build_selector 0%num 0%num 14936%num 0[::]0[::]0%num 0 None.
Definition row n:=nth default_row NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors n.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem compressed_class_clear r:
 List.In r NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors ->
 low 2(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=ones 2 ->
 low 2(NutProof.ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r)!=andB(ones 2)(low 2(NutProof.ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r)) ->
 Store.acc(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Member Low Different.
 have Facts:=proj1(List.Forall_forall _ _)NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors_facts r Member.
 have SourceType:TE.vtyp(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.source_id r)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32.
 { rewrite(@NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.source_identifier r Facts). exact(ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view). }
 have Compare:=DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)
 (NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_id r)(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.guard_id r)(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.source_id r)32 2(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_width r)(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_bits r)(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.literal_width r)(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.literal_bits r)(ones 2)
 (erefl true:2<=32)(@NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_bound r Facts)(@NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_size r Facts)(@NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.literal_bound r Facts)(@NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.literal_size r Facts)SourceType(NutProof.ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.mask_equation view r Member)(NutProof.ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.compare_equation view r Member)
 ltac:(rewrite(@NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.source_identifier r Facts);exact Low)Different.
 exact(NutProof.ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.compare_false_class_false view r Member Compare).
Qed.
Theorem write_ordinary:
 NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->is_zero(Store.acc 8774%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>IM Valid. have Low:=im_low_two _ IM.
 have[id[Member Active]]:=ReferenceMemoryValidActiveRows.ReferenceMemoryValidActiveRows.write_selected view Valid.
 cbn[ReferenceMemoryValidActiveRows.ReferenceMemoryValidActiveRows.write_guards List.In]in Member.
 destruct Member as[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|Absent]]]]]]]];last contradiction.
 - subst id. exists 0. split;first reflexivity.
   exact(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30795 view ltac:(unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 85 right;left;reflexivity)Active).
 - subst id. exists 1. split;first reflexivity.
   exact(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30547 view ltac:(unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 84 right;left;reflexivity)Active).
 - subst id. exists 2. split;first reflexivity.
   exact(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30298 view ltac:(unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 83 right;left;reflexivity)Active).
 - subst id. exists 3. split;first reflexivity.
   exact(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28098 view ltac:(unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 62 right;left;reflexivity)Active).
 - subst id.
   have Clear:=compressed_class_clear(row 4)ltac:(unfold row,NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors;cbn[nth];do 4 right;left;reflexivity)Low ltac:(vm_compute;reflexivity).
   change(Store.acc 27562%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in Clear.
   rewrite Clear in Active. discriminate Active.
 - subst id.
   have Clear:=compressed_class_clear(row 5)ltac:(unfold row,NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors;cbn[nth];do 5 right;left;reflexivity)Low ltac:(vm_compute;reflexivity).
   change(Store.acc 26844%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in Clear.
   rewrite Clear in Active. discriminate Active.
 - subst id.
   have Clear:=compressed_class_clear(row 6)ltac:(unfold row,NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors;cbn[nth];do 6 right;left;reflexivity)Low ltac:(vm_compute;reflexivity).
   change(Store.acc 24549%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in Clear.
   rewrite Clear in Active. discriminate Active.
 - subst id.
   have Clear:=compressed_class_clear(row 7)ltac:(unfold row,NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors;cbn[nth];do 7 right;left;reflexivity)Low ltac:(vm_compute;reflexivity).
   change(Store.acc 23905%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in Clear.
   rewrite Clear in Active. discriminate Active.
Qed.
Theorem read_ordinary:
 NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->is_zero(Store.acc 8781%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.ordinary(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>IM Valid. have Low:=im_low_two _ IM.
 have[id[Member Active]]:=ReferenceMemoryValidActiveRows.ReferenceMemoryValidActiveRows.read_selected view Valid.
 cbn[ReferenceMemoryValidActiveRows.ReferenceMemoryValidActiveRows.read_guards List.In]in Member.
 destruct Member as[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|Absent]]]]]]]]]]];last contradiction.
 - subst id. exists 0. split;first reflexivity.
   exact(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern(ReferenceIMLoadSelection.ReferenceIMLoadSelection.row 0)view(ReferenceIMLoadSelection.ReferenceIMLoadSelection.member 0(erefl true))Active).
 - subst id. exists 1. split;first reflexivity.
   exact(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern(ReferenceIMLoadSelection.ReferenceIMLoadSelection.row 1)view(ReferenceIMLoadSelection.ReferenceIMLoadSelection.member 1(erefl true))Active).
 - subst id. exists 2. split;first reflexivity.
   exact(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern(ReferenceIMLoadSelection.ReferenceIMLoadSelection.row 2)view(ReferenceIMLoadSelection.ReferenceIMLoadSelection.member 2(erefl true))Active).
 - subst id. exists 4. split;first reflexivity.
   exact(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern(ReferenceIMLoadSelection.ReferenceIMLoadSelection.row 4)view(ReferenceIMLoadSelection.ReferenceIMLoadSelection.member 4(erefl true))Active).
 - subst id. exists 5. split;first reflexivity.
   exact(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern(ReferenceIMLoadSelection.ReferenceIMLoadSelection.row 5)view(ReferenceIMLoadSelection.ReferenceIMLoadSelection.member 5(erefl true))Active).
 - subst id. exists 6. split;first reflexivity.
   exact(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern(ReferenceIMLoadSelection.ReferenceIMLoadSelection.row 6)view(ReferenceIMLoadSelection.ReferenceIMLoadSelection.member 6(erefl true))Active).
 - subst id. exists 3. split;first reflexivity.
   exact(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern(ReferenceIMLoadSelection.ReferenceIMLoadSelection.row 3)view(ReferenceIMLoadSelection.ReferenceIMLoadSelection.member 3(erefl true))Active).
 - subst id.
   have Clear:=compressed_class_clear(row 15)ltac:(unfold row,NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors;cbn[nth];do 15 right;left;reflexivity)Low ltac:(vm_compute;reflexivity).
   change(Store.acc 27790%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in Clear.
   rewrite Clear in Active. discriminate Active.
 - subst id.
   have Clear:=compressed_class_clear(row 16)ltac:(unfold row,NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors;cbn[nth];do 16 right;left;reflexivity)Low ltac:(vm_compute;reflexivity).
   change(Store.acc 27167%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in Clear.
   rewrite Clear in Active. discriminate Active.
 - subst id.
   have Clear:=compressed_class_clear(row 17)ltac:(unfold row,NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors;cbn[nth];do 17 right;left;reflexivity)Low ltac:(vm_compute;reflexivity).
   change(Store.acc 24778%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in Clear.
   rewrite Clear in Active. discriminate Active.
 - subst id.
   have Clear:=compressed_class_clear(row 18)ltac:(unfold row,NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors;cbn[nth];do 18 right;left;reflexivity)Low ltac:(vm_compute;reflexivity).
   change(Store.acc 24204%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in Clear.
   rewrite Clear in Active. discriminate Active.
Qed.
End Actual.
End IMReferenceMemoryOrdinarySelection.
Print Assumptions IMReferenceMemoryOrdinarySelection.write_ordinary.
Print Assumptions IMReferenceMemoryOrdinarySelection.read_ordinary.
