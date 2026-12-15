From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceCompressedRDSourceIndex ReferenceCRegisterJumpTarget ReferenceFrontendCControlGuards ReferenceInstructionNormalization CRegisterAddReferenceExclusion ReferenceSLLWGuardExclusion DecoderMaskProjection ReferenceRFIndexedRead.
Module ReferenceCRegisterJumpSourceIndex.
Definition row op:=match op with ReferenceCRegisterJumpTarget.ReferenceCRegisterJumpTarget.CJR=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26805|ReferenceCRegisterJumpTarget.ReferenceCRegisterJumpTarget.CJALR=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26790 end.
Definition guard op:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id(row op).
Lemma member op:List.In(row op)ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows.
Proof. destruct op.
 - exact(ReferenceFrontendCControlGuards.ReferenceFrontendCControlGuards.members RVCFamilyGuards.RVCFamilyGuards.C_JR ltac:(cbn[ReferenceFrontendCControlGuards.ReferenceFrontendCControlGuards.families List.In];tauto)).
 - exact(ReferenceFrontendCControlGuards.ReferenceFrontendCControlGuards.members RVCFamilyGuards.RVCFamilyGuards.C_JALR ltac:(cbn[ReferenceFrontendCControlGuards.ReferenceFrontendCControlGuards.families List.In];tauto)). Qed.
Lemma source_member op:guard op \in map ReferenceRFStandardSources.ReferenceRFStandardSources.control(ReferenceRFStandardSources.ReferenceRFStandardSources.rows false)=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma pattern op:is_zero(Store.acc(guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 andB(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(row op))=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32(row op).
Proof. move=>Active. exact(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern(row op)view(member op)(CRegisterAddReferenceExclusion.CRegisterAddReferenceExclusion.compare_active view(row op)(member op)Active)). Qed.
Lemma low_two op:is_zero(Store.acc(guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 low 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::false;true].
Proof.
 move=>Active.
 have Mask:low 2(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(row op))=ones 2 by destruct op;reflexivity.
 have Literal:low 2(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32(row op))=[::false;true]by destruct op;reflexivity.
 have Low:=DecoderMaskProjection.DecoderMaskProjection.masked_match_low 2(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(row op))(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32(row op))Mask(pattern op Active).
 by rewrite(low_low _ (erefl true:2<=32))Literal in Low.
Qed.
Theorem active_instruction op:
 is_zero(Store.acc(guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Active. have Match:=pattern op Active.
 have Decode:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode view.
 change(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=if is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 32 else if ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(ActualRegisterLane.ActualRegisterLane.lane_store view)then from_nat 32 19 else Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))in Decode.
 case Valid:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Decode.
 - rewrite Decode in Match. destruct op;vm_compute in Match;discriminate Match.
 - split;first exact Valid.
   case Blocked:(ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(ActualRegisterLane.ActualRegisterLane.lane_store view))in Decode;last exact Decode.
   rewrite Decode in Match. destruct op;vm_compute in Match;discriminate Match.
Qed.
Theorem actual_index op:
 is_zero(Store.acc(guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 21679%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active. have[Valid _]:=active_instruction op Active.
 apply(ReferenceCompressedRDSourceIndex.ReferenceCompressedRDSourceIndex.actual_index view ltac:(rewrite(low_two op Active);reflexivity)Valid).
 have Rows:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ (source_member op).
 apply List.in_map_iff in Rows as[r[Same Member]]. exists r. split;first exact Member. by rewrite Same.
Qed.
Theorem actual_operand op:
 is_zero(Store.acc(guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 20102%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)
 (Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))))(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 pose port:=head(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ReadPort 0%num[::]0%num)ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports.
 have PortMember:List.In port ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports by left.
 have Read:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read port view PortMember.
 change(Store.acc 20102%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(Store.acc 21679%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Read.
 by rewrite(actual_index op Active)in Read.
Qed.
End Actual.
End ReferenceCRegisterJumpSourceIndex.
