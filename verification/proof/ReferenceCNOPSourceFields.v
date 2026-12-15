From NutProof Require DUTBitwiseFunctionSelection.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CNOPInstructionClassDecode ReferenceCNOPGuardExclusion ReferenceInstructionNormalization.
Module ReferenceCNOPSourceFields.
Lemma pattern_from_low_match word:
 andB(low 32 word)(ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.mask32 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25087)=ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.literal32 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25087 ->CNOPInstructionClassDecode.CNOPInstructionClassDecode.pattern word.
Proof.
 move=>Match. unfold CNOPInstructionClassDecode.CNOPInstructionClassDecode.pattern. apply/eqP.
 have Mask:CNOPInstructionClassDecode.CNOPInstructionClassDecode.mask=zext 32(ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.mask32 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25087)by vm_compute.
 have Width:size(ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.mask32 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25087)=32 by vm_compute.
 have Keep:low 64 CNOPInstructionClassDecode.CNOPInstructionClassDecode.mask=CNOPInstructionClassDecode.CNOPInstructionClassDecode.mask by vm_compute.
 rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB Keep Mask(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.andB_narrow 32 32 word(ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.mask32 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25087)Width)Match.
 reflexivity.
Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma active_instruction:
 is_zero(Store.acc 25087%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Active. have Match:=ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.selected_pattern ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25087 view ReferenceCNOPGuardExclusion.ReferenceCNOPGuardExclusion.selected_member Active.
 have Decode:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode view.
 change(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=if is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 32 else if ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(ActualRegisterLane.ActualRegisterLane.lane_store view)then from_nat 32 19 else Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))in Decode.
 case Valid:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Decode.
 - rewrite Decode in Match. vm_compute in Match. discriminate Match.
 - split;first exact Valid.
   case Blocked:(ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(ActualRegisterLane.ActualRegisterLane.lane_store view))in Decode;last exact Decode.
   rewrite Decode in Match. vm_compute in Match. discriminate Match.
Qed.
End Actual.
End ReferenceCNOPSourceFields.
