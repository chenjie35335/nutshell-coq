From NutProof Require CheckerRVCBitwiseReadAgreement.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CSUBInstructionClassDecode ReferenceCSUBGuardExclusion ReferenceInstructionNormalization ReferenceRVCBitwiseSources ReferenceRFIndexedRead ReferenceBitwiseImmediateI ReferenceRFStandardSourceLeaves DUTRVCBitwiseReadIndices.
Module ReferenceCSUBSourceFields.







Lemma pattern_from_low_match word:
 andB(low 32 word)(ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.mask32 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25100)=ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.literal32 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25100 ->CSUBInstructionClassDecode.CSUBInstructionClassDecode.pattern word.
Proof.
 move=>Match. unfold CSUBInstructionClassDecode.CSUBInstructionClassDecode.pattern. apply/eqP.
 have Mask:CSUBInstructionClassDecode.CSUBInstructionClassDecode.mask=zext 32(ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.mask32 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25100)by vm_compute.
 have Width:size(ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.mask32 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25100)=32 by vm_compute.
 have Keep:low 64 CSUBInstructionClassDecode.CSUBInstructionClassDecode.mask=CSUBInstructionClassDecode.CSUBInstructionClassDecode.mask by vm_compute.
 rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB Keep Mask(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.andB_narrow 32 32 word(ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.mask32 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25100)Width)Match.
 reflexivity.
Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma active_instruction:
 is_zero(Store.acc 25100%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Active. have Match:=ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.selected_pattern ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25100 view ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.selected_member Active.
 have Decode:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode view.
 change(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=if is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 32 else if ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(ActualRegisterLane.ActualRegisterLane.lane_store view)then from_nat 32 19 else Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))in Decode.
 case Valid:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Decode.
 - rewrite Decode in Match. vm_compute in Match. discriminate Match.
 - split;first exact Valid.
   case Blocked:(ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(ActualRegisterLane.ActualRegisterLane.lane_store view))in Decode;last exact Decode.
   rewrite Decode in Match. vm_compute in Match. discriminate Match.
Qed.
Lemma left_base:is_zero(Store.acc 25100%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 27525%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. move=>Active.
 have M23511:List.In 23511%num ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.targets.
 { unfold ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.targets. apply List.in_or_app. left. change(List.In(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23511)(map ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows)). apply List.in_map. unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 33 right;left;reflexivity. }
 have Z23511:is_zero(Store.acc 23511%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite(ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.family_excludes view Active _ M23511 Logic.eq_refl).
 have N27525:=ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.mux3 view(300,118)27525%num 23511%num 27527%num 27526%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 have M23665:List.In 23665%num ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.targets.
 { unfold ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.targets. apply List.in_or_app. left. change(List.In(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23665)(map ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows)). apply List.in_map. unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 34 right;left;reflexivity. }
 have Z23665:is_zero(Store.acc 23665%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite(ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.family_excludes view Active _ M23665 Logic.eq_refl).
 have N27526:=ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.mux3 view(300,117)27526%num 23665%num 27529%num 27528%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 have M23905:List.In 23905%num ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.targets.
 { unfold ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.targets. apply List.in_or_app. left. change(List.In(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23905)(map ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows)). apply List.in_map. unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 36 right;left;reflexivity. }
 have Z23905:is_zero(Store.acc 23905%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite(ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.family_excludes view Active _ M23905 Logic.eq_refl).
 have N27528:=ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.mux3 view(300,116)27528%num 23905%num 27531%num 27530%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 have M24204:List.In 24204%num ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.targets.
 { unfold ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.targets. apply List.in_or_app. left. change(List.In(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24204)(map ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows)). apply List.in_map. unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 37 right;left;reflexivity. }
 have Z24204:is_zero(Store.acc 24204%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite(ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.family_excludes view Active _ M24204 Logic.eq_refl).
 have N27530:=ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.mux3 view(300,115)27530%num 24204%num 27533%num 27532%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 have N27532:=ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.mux3 view(300,114)27532%num 25100%num 27535%num 27534%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite N27525 N27526 N27528 N27530 N27532 Z23511 Z23665 Z23905 Z24204 Active.
 rewrite (ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.leaf_27535 view).
 by rewrite !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _).
Qed.
Lemma right_base:is_zero(Store.acc 25100%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 27102%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 4 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. move=>Active.
 have M23511:List.In 23511%num ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.targets.
 { unfold ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.targets. apply List.in_or_app. left. change(List.In(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23511)(map ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows)). apply List.in_map. unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 33 right;left;reflexivity. }
 have Z23511:is_zero(Store.acc 23511%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite(ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.family_excludes view Active _ M23511 Logic.eq_refl).
 have N27102:=ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.mux3 view(304,115)27102%num 23511%num 27104%num 27103%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 have M23665:List.In 23665%num ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.targets.
 { unfold ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.targets. apply List.in_or_app. left. change(List.In(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23665)(map ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows)). apply List.in_map. unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 34 right;left;reflexivity. }
 have Z23665:is_zero(Store.acc 23665%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite(ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.family_excludes view Active _ M23665 Logic.eq_refl).
 have N27103:=ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.mux3 view(304,114)27103%num 23665%num 27106%num 27105%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 have M23905:List.In 23905%num ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.targets.
 { unfold ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.targets. apply List.in_or_app. left. change(List.In(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23905)(map ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows)). apply List.in_map. unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 36 right;left;reflexivity. }
 have Z23905:is_zero(Store.acc 23905%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite(ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.family_excludes view Active _ M23905 Logic.eq_refl).
 have N27105:=ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.mux3 view(304,113)27105%num 23905%num 27108%num 27107%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 have N27107:=ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.mux3 view(304,112)27107%num 25100%num 27110%num 27109%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite N27102 N27103 N27105 N27107 Z23511 Z23665 Z23905 Active.
 rewrite (ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.leaf_27110 view).
 by rewrite !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 4 2 _).
Qed.
Lemma actual_fields:
 is_zero(Store.acc 25100%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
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
 {
 have M23511:List.In 23511%num ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.targets.
 { unfold ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.targets. apply List.in_or_app. left. change(List.In(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23511)(map ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows)). apply List.in_map. unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 33 right;left;reflexivity. }
 have Z23511:is_zero(Store.acc 23511%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite(ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.family_excludes view Active _ M23511 Logic.eq_refl).
 have N27506:=ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.mux3 view(301,13)27506%num 23511%num 24197%num 27507%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 have M23665:List.In 23665%num ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.targets.
 { unfold ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.targets. apply List.in_or_app. left. change(List.In(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23665)(map ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows)). apply List.in_map. unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 34 right;left;reflexivity. }
 have Z23665:is_zero(Store.acc 23665%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite(ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.family_excludes view Active _ M23665 Logic.eq_refl).
 have N27507:=ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.mux3 view(301,12)27507%num 23665%num 24197%num 27508%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 have M24204:List.In 24204%num ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.targets.
 { unfold ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.targets. apply List.in_or_app. left. change(List.In(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24204)(map ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows)). apply List.in_map. unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 37 right;left;reflexivity. }
 have Z24204:is_zero(Store.acc 24204%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite(ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.family_excludes view Active _ M24204 Logic.eq_refl).
 have N27508:=ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.mux3 view(301,11)27508%num 24204%num 27510%num 27509%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 have N27509:=ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.mux3 view(301,10)27509%num 25100%num 24197%num 27511%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite N27506 N27507 N27508 N27509 Z23511 Z23665 Z24204 Active.
 rewrite Base.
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
 is_zero(Store.acc 25100%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 25210%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))9 7 /\
 Store.acc 25178%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))4 2 /\
 Store.acc 25170%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))9 7.
Proof.
 move=>Active. have[Left Right]:=actual_fields Active.
 rewrite !(CheckerRVCBitwiseReadAgreement.CheckerRVCBitwiseReadAgreement.prime_index _ 9 7 Logic.eq_refl) !(CheckerRVCBitwiseReadAgreement.CheckerRVCBitwiseReadAgreement.prime_index _ 4 2 Logic.eq_refl).
 split.
 - exact(ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.port_cat view(319,64)25210%num 23659%num _ Logic.eq_refl Logic.eq_refl Logic.eq_refl(size_extract 9 7 _)Left).
 - split.
   + exact(ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.port_cat view(319,65)25178%num 23624%num _ Logic.eq_refl Logic.eq_refl Logic.eq_refl(size_extract 4 2 _)Right).
   + exact(ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.port_cat view(319,63)25170%num 23659%num _ Logic.eq_refl Logic.eq_refl Logic.eq_refl(size_extract 9 7 _)Left).
Qed.
Definition left_port:=nth(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ReadPort 0%num[::]0%num)ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports 17.
Definition right_port:=nth(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ReadPort 0%num[::]0%num)ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports 18.
Theorem actual_reads:
 is_zero(Store.acc 25100%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 25176%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(Store.acc 25210%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))) (ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 25175%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(Store.acc 25178%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active. split.
 - exact(ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read left_port view ltac:(unfold left_port,ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports;do 17 right;left;reflexivity)).
 - exact(ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read right_port view ltac:(unfold right_port,ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports;do 18 right;left;reflexivity)).
Qed.
End Actual.
End ReferenceCSUBSourceFields.
