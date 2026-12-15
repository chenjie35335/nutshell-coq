From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ReferenceMemoryValidActiveRows DecoderMaskProjection MemoryZeroStoreInstruction MemoryOrdinaryLoadInstruction ReferenceIMLoadSelection CompressedMemoryDecodeSelection ReferenceSLLWGuardExclusion ReferenceCompressedMemoryGuardExclusion CRegisterAddReferenceExclusion.
Module IMCMemoryActualSelection.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma compressed_pattern op:
 is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active. apply CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.from_low_match.
 exact(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.ref_row op)view(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.ref_member op)(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.selected_compare view op Active)).
Qed.
Theorem write_selected:
 is_zero(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) \/
 exists op,CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=true /\
 is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Valid.
 have[id[Member Active]]:=ReferenceMemoryValidActiveRows.ReferenceMemoryValidActiveRows.write_selected view Valid.
 cbn[ReferenceMemoryValidActiveRows.ReferenceMemoryValidActiveRows.write_guards List.In]in Member.
 destruct Member as[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|Absent]]]]]]]];last contradiction.
 - subst id. left. exists 0. split;first reflexivity.
   exact(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30795 view ltac:(unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 85 right;left;reflexivity)Active).
 - subst id. left. exists 1. split;first reflexivity.
   exact(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30547 view ltac:(unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 84 right;left;reflexivity)Active).
 - subst id. left. exists 2. split;first reflexivity.
   exact(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30298 view ltac:(unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 83 right;left;reflexivity)Active).
 - subst id. left. exists 3. split;first reflexivity.
   exact(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28098 view ltac:(unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 62 right;left;reflexivity)Active).
 - subst id. right. exists CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSWSP. split;first reflexivity. split;first exact Active. exact(compressed_pattern CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSWSP Active).
 - subst id. right. exists CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSW. split;first reflexivity. split;first exact Active. exact(compressed_pattern CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSW Active).
 - subst id. right. exists CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSDSP. split;first reflexivity. split;first exact Active. exact(compressed_pattern CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSDSP Active).
 - subst id. right. exists CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSD. split;first reflexivity. split;first exact Active. exact(compressed_pattern CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSD Active).
Qed.
Theorem read_selected:
 is_zero(Store.acc 8781%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.ordinary(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) \/
 exists op,CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=false /\
 is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Valid.
 have[id[Member Active]]:=ReferenceMemoryValidActiveRows.ReferenceMemoryValidActiveRows.read_selected view Valid.
 cbn[ReferenceMemoryValidActiveRows.ReferenceMemoryValidActiveRows.read_guards List.In]in Member.
 destruct Member as[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|Absent]]]]]]]]]]];last contradiction.
 - subst id. left. exists 0. split;first reflexivity.
   exact(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern(ReferenceIMLoadSelection.ReferenceIMLoadSelection.row 0)view(ReferenceIMLoadSelection.ReferenceIMLoadSelection.member 0(erefl true))Active).
 - subst id. left. exists 1. split;first reflexivity.
   exact(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern(ReferenceIMLoadSelection.ReferenceIMLoadSelection.row 1)view(ReferenceIMLoadSelection.ReferenceIMLoadSelection.member 1(erefl true))Active).
 - subst id. left. exists 2. split;first reflexivity.
   exact(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern(ReferenceIMLoadSelection.ReferenceIMLoadSelection.row 2)view(ReferenceIMLoadSelection.ReferenceIMLoadSelection.member 2(erefl true))Active).
 - subst id. left. exists 4. split;first reflexivity.
   exact(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern(ReferenceIMLoadSelection.ReferenceIMLoadSelection.row 4)view(ReferenceIMLoadSelection.ReferenceIMLoadSelection.member 4(erefl true))Active).
 - subst id. left. exists 5. split;first reflexivity.
   exact(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern(ReferenceIMLoadSelection.ReferenceIMLoadSelection.row 5)view(ReferenceIMLoadSelection.ReferenceIMLoadSelection.member 5(erefl true))Active).
 - subst id. left. exists 6. split;first reflexivity.
   exact(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern(ReferenceIMLoadSelection.ReferenceIMLoadSelection.row 6)view(ReferenceIMLoadSelection.ReferenceIMLoadSelection.member 6(erefl true))Active).
 - subst id. left. exists 3. split;first reflexivity.
   exact(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern(ReferenceIMLoadSelection.ReferenceIMLoadSelection.row 3)view(ReferenceIMLoadSelection.ReferenceIMLoadSelection.member 3(erefl true))Active).
 - subst id. right. exists CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLWSP. split;first reflexivity. split;first exact Active. exact(compressed_pattern CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLWSP Active).
 - subst id. right. exists CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLW. split;first reflexivity. split;first exact Active. exact(compressed_pattern CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLW Active).
 - subst id. right. exists CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLDSP. split;first reflexivity. split;first exact Active. exact(compressed_pattern CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLDSP Active).
 - subst id. right. exists CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLD. split;first reflexivity. split;first exact Active. exact(compressed_pattern CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLD Active).
Qed.
Lemma pattern_low_match op word:
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op word ->
 andB(low 32 word)(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.ref_row op))=
 ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.ref_row op).
Proof.
 move/eqP=>Match. have Low:=f_equal(low 32)Match.
 rewrite(low_low _ (Logic.eq_refl true:32<=64))DecoderMaskProjection.DecoderMaskProjection.low_andB in Low.
 have Mask:low 32(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.mask op)=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.ref_row op)by destruct op;reflexivity.
 have Literal:low 32(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.literal op)=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.ref_row op)by destruct op;reflexivity.
 by rewrite Mask Literal in Low;exact(Logic.eq_sym Low).
Qed.
Lemma pattern_unique op r:
 List.In r ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows ->
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r=CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op.
Proof.
 move=>Member Pattern Active.
 have Selected:=pattern_low_match op _ Pattern.
 have Other:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern r view Member(CRegisterAddReferenceExclusion.CRegisterAddReferenceExclusion.compare_active view r Member Active).
 have Cert:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (ReferenceCompressedMemoryGuardExclusion.ReferenceCompressedMemoryGuardExclusion.disjoint_table op Logic.eq_refl)Member.
 move/orP:Cert=>[/eqP Same|Different];first exact Same.
 have[W1 _]:=proj1(List.Forall_forall _ _)ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.padded(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.ref_row op)(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.ref_member op).
 have[W2 _]:=proj1(List.Forall_forall _ _)ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.padded r Member.
 have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.ref_row op))(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r)(size_low _ _)W1 W2.
 rewrite Selected Other in Cross. by rewrite Cross eqxx in Different.
Qed.
Definition memory_guards write:=if write then ReferenceMemoryValidActiveRows.ReferenceMemoryValidActiveRows.write_guards else ReferenceMemoryValidActiveRows.ReferenceMemoryValidActiveRows.read_guards.
Lemma row_coverage write:
 all(fun id=>id \in map ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows)(memory_guards write)=true.
Proof. destruct write;vm_compute;reflexivity. Qed.
Theorem compressed_selected op:
 is_zero(Store.acc(if CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op then 8774%num else 8781%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Valid Pattern.
 have[id[Inside Active]]:exists id,List.In id(memory_guards(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op)) /\is_zero(Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { case Store:(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op)in Valid|-*.
   - exact(ReferenceMemoryValidActiveRows.ReferenceMemoryValidActiveRows.write_selected view Valid).
   - exact(ReferenceMemoryValidActiveRows.ReferenceMemoryValidActiveRows.read_selected view Valid). }
 have Member:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (row_coverage _)Inside.
 have Mapped:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member.
 apply List.in_map_iff in Mapped as[r[Same Row]].
 rewrite -Same in Active. have Unique:=pattern_unique op r Row Pattern Active.
 by rewrite Unique in Active.
Qed.
End Actual.
End IMCMemoryActualSelection.
