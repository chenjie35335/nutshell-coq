From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require FrontendIMInstructionDomain ReferenceMemoryValidActiveRows ReferenceMemoryWidthFromMask DecoderMaskMismatchProjection DecoderMaskProjection ReferenceMemoryInstructionView MemoryZeroStoreInstruction MemoryOrdinaryLoadInstruction ReferenceIMLoadSelection.
Module IMReferenceMemoryOrdinarySelection.
Module I:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module G:=ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.
Module M:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.
Module B:=ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.
Module W:=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Lemma im_low_two_certificate:
 all(fun row=>(low 2(M.mask32 row)==ones 2)&&(low 2(M.literal32 row)==ones 2))G.im_rows=true.
Proof. vm_compute. reflexivity. Qed.
Theorem im_low_two word:I.im_word word ->low 2 word=ones 2.
Proof.
 move=>[row[Member Pattern]].
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ im_low_two_certificate Member.
 move/andP:Check=>[/eqP Mask /eqP Literal].
 have Low:=f_equal(low 2)Pattern.
 rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB(low_low _ (erefl true:2<=32))Mask Literal in Low.
 have And:=andB1(low 2 word). rewrite size_low in And. by rewrite And in Low.
Qed.
Definition default_row:=B.Build_selector 0%num 0%num 14936%num 0[::]0[::]0%num 0 None.
Definition row n:=nth default_row B.selectors n.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Theorem compressed_class_clear r:
 List.In r B.selectors ->
 low 2(Store.acc 14936%num(A.lane_store view))=ones 2 ->
 low 2(W.ref_literal r)!=andB(ones 2)(low 2(W.ref_mask r)) ->
 Store.acc(B.class_guard r)(A.lane_store view)=[::false].
Proof.
 move=>Member Low Different.
 have Facts:=proj1(List.Forall_forall _ _)B.selectors_facts r Member.
 have SourceType:TE.vtyp(B.source_id r)(V.view_types view)=Fuint 32.
 { rewrite(@B.source_identifier r Facts). exact(ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view). }
 have Compare:=DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase[::](V.view_types view)(A.lane_store view)
 (B.mask_id r)(B.guard_id r)(B.source_id r)32 2(B.mask_width r)(B.mask_bits r)(B.literal_width r)(B.literal_bits r)(ones 2)
 (erefl true:2<=32)(@B.mask_bound r Facts)(@B.mask_size r Facts)(@B.literal_bound r Facts)(@B.literal_size r Facts)SourceType(W.mask_equation view r Member)(W.compare_equation view r Member)
 ltac:(rewrite(@B.source_identifier r Facts);exact Low)Different.
 exact(W.compare_false_class_false view r Member Compare).
Qed.
Theorem write_ordinary:
 I.im_word(Store.acc 14936%num(A.lane_store view)) ->is_zero(Store.acc 8774%num(A.lane_store view))=false ->
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 14936%num(A.lane_store view)).
Proof.
 move=>IM Valid. have Low:=im_low_two _ IM.
 have[id[Member Active]]:=ReferenceMemoryValidActiveRows.ReferenceMemoryValidActiveRows.write_selected view Valid.
 cbn[ReferenceMemoryValidActiveRows.ReferenceMemoryValidActiveRows.write_guards List.In]in Member.
 destruct Member as[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|Absent]]]]]]]];last contradiction.
 - subst id. exists 0. split;first reflexivity.
   exact(M.selected_pattern ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30795 view ltac:(unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 85 right;left;reflexivity)Active).
 - subst id. exists 1. split;first reflexivity.
   exact(M.selected_pattern ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30547 view ltac:(unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 84 right;left;reflexivity)Active).
 - subst id. exists 2. split;first reflexivity.
   exact(M.selected_pattern ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30298 view ltac:(unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 83 right;left;reflexivity)Active).
 - subst id. exists 3. split;first reflexivity.
   exact(M.selected_pattern ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28098 view ltac:(unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 62 right;left;reflexivity)Active).
 - subst id.
   have Clear:=compressed_class_clear(row 4)ltac:(unfold row,B.selectors;cbn[nth];do 4 right;left;reflexivity)Low ltac:(vm_compute;reflexivity).
   change(Store.acc 27562%num(A.lane_store view)=[::false])in Clear.
   rewrite Clear in Active. discriminate Active.
 - subst id.
   have Clear:=compressed_class_clear(row 5)ltac:(unfold row,B.selectors;cbn[nth];do 5 right;left;reflexivity)Low ltac:(vm_compute;reflexivity).
   change(Store.acc 26844%num(A.lane_store view)=[::false])in Clear.
   rewrite Clear in Active. discriminate Active.
 - subst id.
   have Clear:=compressed_class_clear(row 6)ltac:(unfold row,B.selectors;cbn[nth];do 6 right;left;reflexivity)Low ltac:(vm_compute;reflexivity).
   change(Store.acc 24549%num(A.lane_store view)=[::false])in Clear.
   rewrite Clear in Active. discriminate Active.
 - subst id.
   have Clear:=compressed_class_clear(row 7)ltac:(unfold row,B.selectors;cbn[nth];do 7 right;left;reflexivity)Low ltac:(vm_compute;reflexivity).
   change(Store.acc 23905%num(A.lane_store view)=[::false])in Clear.
   rewrite Clear in Active. discriminate Active.
Qed.
Theorem read_ordinary:
 I.im_word(Store.acc 14936%num(A.lane_store view)) ->is_zero(Store.acc 8781%num(A.lane_store view))=false ->
 MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.ordinary(Store.acc 14936%num(A.lane_store view)).
Proof.
 move=>IM Valid. have Low:=im_low_two _ IM.
 have[id[Member Active]]:=ReferenceMemoryValidActiveRows.ReferenceMemoryValidActiveRows.read_selected view Valid.
 cbn[ReferenceMemoryValidActiveRows.ReferenceMemoryValidActiveRows.read_guards List.In]in Member.
 destruct Member as[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|Absent]]]]]]]]]]];last contradiction.
 - subst id. exists 0. split;first reflexivity.
   exact(M.selected_pattern(ReferenceIMLoadSelection.ReferenceIMLoadSelection.row 0)view(ReferenceIMLoadSelection.ReferenceIMLoadSelection.member 0(erefl true))Active).
 - subst id. exists 1. split;first reflexivity.
   exact(M.selected_pattern(ReferenceIMLoadSelection.ReferenceIMLoadSelection.row 1)view(ReferenceIMLoadSelection.ReferenceIMLoadSelection.member 1(erefl true))Active).
 - subst id. exists 2. split;first reflexivity.
   exact(M.selected_pattern(ReferenceIMLoadSelection.ReferenceIMLoadSelection.row 2)view(ReferenceIMLoadSelection.ReferenceIMLoadSelection.member 2(erefl true))Active).
 - subst id. exists 4. split;first reflexivity.
   exact(M.selected_pattern(ReferenceIMLoadSelection.ReferenceIMLoadSelection.row 4)view(ReferenceIMLoadSelection.ReferenceIMLoadSelection.member 4(erefl true))Active).
 - subst id. exists 5. split;first reflexivity.
   exact(M.selected_pattern(ReferenceIMLoadSelection.ReferenceIMLoadSelection.row 5)view(ReferenceIMLoadSelection.ReferenceIMLoadSelection.member 5(erefl true))Active).
 - subst id. exists 6. split;first reflexivity.
   exact(M.selected_pattern(ReferenceIMLoadSelection.ReferenceIMLoadSelection.row 6)view(ReferenceIMLoadSelection.ReferenceIMLoadSelection.member 6(erefl true))Active).
 - subst id. exists 3. split;first reflexivity.
   exact(M.selected_pattern(ReferenceIMLoadSelection.ReferenceIMLoadSelection.row 3)view(ReferenceIMLoadSelection.ReferenceIMLoadSelection.member 3(erefl true))Active).
 - subst id.
   have Clear:=compressed_class_clear(row 15)ltac:(unfold row,B.selectors;cbn[nth];do 15 right;left;reflexivity)Low ltac:(vm_compute;reflexivity).
   change(Store.acc 27790%num(A.lane_store view)=[::false])in Clear.
   rewrite Clear in Active. discriminate Active.
 - subst id.
   have Clear:=compressed_class_clear(row 16)ltac:(unfold row,B.selectors;cbn[nth];do 16 right;left;reflexivity)Low ltac:(vm_compute;reflexivity).
   change(Store.acc 27167%num(A.lane_store view)=[::false])in Clear.
   rewrite Clear in Active. discriminate Active.
 - subst id.
   have Clear:=compressed_class_clear(row 17)ltac:(unfold row,B.selectors;cbn[nth];do 17 right;left;reflexivity)Low ltac:(vm_compute;reflexivity).
   change(Store.acc 24778%num(A.lane_store view)=[::false])in Clear.
   rewrite Clear in Active. discriminate Active.
 - subst id.
   have Clear:=compressed_class_clear(row 18)ltac:(unfold row,B.selectors;cbn[nth];do 18 right;left;reflexivity)Low ltac:(vm_compute;reflexivity).
   change(Store.acc 24204%num(A.lane_store view)=[::false])in Clear.
   rewrite Clear in Active. discriminate Active.
Qed.
End Actual.
End IMReferenceMemoryOrdinarySelection.
Print Assumptions IMReferenceMemoryOrdinarySelection.write_ordinary.
Print Assumptions IMReferenceMemoryOrdinarySelection.read_ordinary.
