From NutProof Require CSUBWInstructionClassDecode.
From NutProof Require CheckerRVCBitwiseReadAgreement.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ReferenceCSUBGuardExclusion ReferenceCSUBWGuardExclusion ReferenceInstructionNormalization ReferenceRVCBitwiseSources ReferenceRFIndexedRead ReferenceBitwiseImmediateI ReferenceRFStandardSourceLeaves DUTRVCBitwiseReadIndices.
Module ReferenceCSUBWSourceFields.
Lemma pattern_from_low_match word:
 andB(low 32 word)(ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.mask32 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23511)=ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.literal32 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23511 ->CSUBWInstructionClassDecode.CSUBWInstructionClassDecode.pattern word.
Proof.
 move=>Match. unfold CSUBWInstructionClassDecode.CSUBWInstructionClassDecode.pattern. apply/eqP.
 have Mask:CSUBWInstructionClassDecode.CSUBWInstructionClassDecode.mask=zext 32(ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.mask32 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23511)by vm_compute.
 have Width:size(ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.mask32 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23511)=32 by vm_compute.
 have Keep:low 64 CSUBWInstructionClassDecode.CSUBWInstructionClassDecode.mask=CSUBWInstructionClassDecode.CSUBWInstructionClassDecode.mask by vm_compute.
 rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB Keep Mask(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.andB_narrow 32 32 word(ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.mask32 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23511)Width)Match.
 reflexivity.
Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma active_instruction:
 is_zero(Store.acc 23511%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Active. have Match:=ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.selected_pattern ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23511 view ReferenceCSUBWGuardExclusion.ReferenceCSUBWGuardExclusion.selected_member Active.
 have Decode:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode view.
 change(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=if is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 32 else if ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(ActualRegisterLane.ActualRegisterLane.lane_store view)then from_nat 32 19 else Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))in Decode.
 case Valid:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Decode.
 - rewrite Decode in Match. vm_compute in Match. discriminate Match.
 - split;first exact Valid.
   case Blocked:(ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(ActualRegisterLane.ActualRegisterLane.lane_store view))in Decode;last exact Decode.
   rewrite Decode in Match. vm_compute in Match. discriminate Match.
Qed.
Lemma left_base:is_zero(Store.acc 23511%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 27525%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. move=>Active.

 have First:=ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.mux3 view(300,118)27525%num 23511%num 27527%num 27526%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.

 rewrite First  Active (ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.leaf_27527 view).
 by rewrite !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _).
Qed.
Lemma right_base:is_zero(Store.acc 23511%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 27102%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 4 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. move=>Active.

 have First:=ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.mux3 view(304,115)27102%num 23511%num 27104%num 27103%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.

 rewrite First  Active (ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.leaf_27104 view).
 by rewrite !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _).
Qed.
Lemma actual_fields:
 is_zero(Store.acc 23511%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 23659%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 23624%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 4 2(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active. have[Valid Decode]:=active_instruction Active.
 have Left:=left_base Active. have Right:=right_base Active.
 have E27524:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(300,119)27524%num 27525%num 3 Logic.eq_refl Logic.eq_refl(ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.type3 view 27525%num Logic.eq_refl)Valid.
 have E24197:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(300,120)24197%num 27524%num 3 Logic.eq_refl Logic.eq_refl(ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.type3 view 27524%num Logic.eq_refl).
 have Base:Store.acc 24197%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { by rewrite E24197 E27524 Left Decode !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _). }
 have Outer:Store.acc 27506%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { have First:=ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.mux3 view(301,13)27506%num 23511%num 24197%num 27507%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite First Active Base.
 by rewrite !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _).
 }
 have E27505:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(301,14)27505%num 27506%num 3 Logic.eq_refl Logic.eq_refl(ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.type3 view 27506%num Logic.eq_refl)Valid.
 have E23659:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(301,15)23659%num 27505%num 3 Logic.eq_refl Logic.eq_refl(ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.type3 view 27505%num Logic.eq_refl).
 have E27101:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(304,116)27101%num 27102%num 3 Logic.eq_refl Logic.eq_refl(ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.type3 view 27102%num Logic.eq_refl)Valid.
 have E23624:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(304,117)23624%num 27101%num 3 Logic.eq_refl Logic.eq_refl(ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.type3 view 27101%num Logic.eq_refl).
 split.
 - by rewrite E23659 E27505 Outer !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _).
 - by rewrite E23624 E27101 Right Decode !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _).
Qed.
Theorem actual_indices:
 is_zero(Store.acc 23511%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 23628%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))9 7 /\
 Store.acc 23593%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))4 2 /\
 Store.acc 23581%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))9 7.
Proof.
 move=>Active. have[Left Right]:=actual_fields Active.
 rewrite !(CheckerRVCBitwiseReadAgreement.CheckerRVCBitwiseReadAgreement.prime_index _ 9 7 Logic.eq_refl) !(CheckerRVCBitwiseReadAgreement.CheckerRVCBitwiseReadAgreement.prime_index _ 4 2 Logic.eq_refl).
 split.
 - exact(ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.port_cat view(333,115)23628%num 23659%num _ Logic.eq_refl Logic.eq_refl Logic.eq_refl(size_extract 9 7 _)Left).
 - split.
   + exact(ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.port_cat view(334,22)23593%num 23624%num _ Logic.eq_refl Logic.eq_refl Logic.eq_refl(size_extract 4 2 _)Right).
   + exact(ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.port_cat view(333,114)23581%num 23659%num _ Logic.eq_refl Logic.eq_refl Logic.eq_refl(size_extract 9 7 _)Left).
Qed.
Definition left_port:=nth(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ReadPort 0%num[::]0%num)ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports 24.
Definition right_port:=nth(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ReadPort 0%num[::]0%num)ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports 25.
Theorem actual_reads:
 is_zero(Store.acc 23511%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 23626%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(Store.acc 23628%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))) (ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 23591%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(Store.acc 23593%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active. split.
 - exact(ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read left_port view ltac:(unfold left_port,ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports;do 24 right;left;reflexivity)).
 - exact(ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read right_port view ltac:(unfold right_port,ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports;do 25 right;left;reflexivity)).
Qed.
End Actual.
End ReferenceCSUBWSourceFields.
