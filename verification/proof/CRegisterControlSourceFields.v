From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CControlSourceTags CControlSourceKinds CControlCaptureModes CRegisterControlImmediateLookup CSRRegisterSourceKindWord DUTRVCImmediateInterpretation DUTRawDecodedImmediate.
Module CRegisterControlSourceFields.
Definition register_op op:=op=CControlCaptureDecode.CControlCaptureDecode.O.CJR \/ op=CControlCaptureDecode.CControlCaptureDecode.O.CJALR.
Lemma low_two op word:register_op op ->CControlCaptureDecode.CControlCaptureDecode.O.pattern op word ->low 2 word=[::false;true].
Proof.
 move=>Cases /andP[Pure _]. change ((CControlCaptureDecode.CControlCaptureDecode.literal op == low 64 (andB word(CControlCaptureDecode.CControlCaptureDecode.mask op)))=true) in Pure.
 have Low:=f_equal(low 2)(elimT eqP Pure).
 have Mask:low 2(CControlCaptureDecode.CControlCaptureDecode.mask op)=ones 2 by destruct Cases as[Case|Case];subst op;reflexivity.
 have Literal:low 2(CControlCaptureDecode.CControlCaptureDecode.literal op)=[::false;true] by destruct Cases as[Case|Case];subst op;reflexivity.
 rewrite(low_low _ (erefl true:2<=64))DecoderMaskProjection.DecoderMaskProjection.low_andB Mask Literal in Low.
 have And:=andB1(low 2 word). rewrite size_low in And. rewrite And in Low. symmetry. exact Low.
Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem compressed op:register_op op ->CControlCaptureDecode.CControlCaptureDecode.O.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false(ActualRegisterLane.ActualRegisterLane.lane_store view)=true.
Proof. move=>Cases Pattern. by rewrite /DUTRawRegisterSource.DUTRawRegisterSource.is_compressed /DUTRawRegisterSource.DUTRawRegisterSource.instruction_word CSRRegisterSourceKindWord.CSRRegisterSourceKindWord.checker_low2 /DUTRawRegisterSource.DUTRawRegisterSource.instruction(low_two op _ Cases Pattern). Qed.
Theorem kinds op:register_op op ->CControlCaptureDecode.CControlCaptureDecode.O.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 3349%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 3348%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Cases Pattern Clear. have Class:=CControlSourceKinds.CControlSourceKinds.class_tag view op Pattern Clear.
 have Class4:DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(ActualRegisterLane.ActualRegisterLane.lane_store view)=4 by rewrite Class;destruct Cases as[Case|Case];subst op;reflexivity.
 have[Left Right]:=DUTRawSourceKinds.DUTRawSourceKinds.actual_kinds view false.
 rewrite /DUTRawSourceKinds.DUTRawSourceKinds.kind1 Class4 andbF in Left.
 rewrite /DUTRawSourceKinds.DUTRawSourceKinds.kind2 Class4 in Right. exact(conj Left Right).
Qed.
Theorem index op:register_op op ->CControlCaptureDecode.CControlCaptureDecode.O.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 3345%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Cases Pattern Clear. have Class:=CControlSourceKinds.CControlSourceKinds.class_tag view op Pattern Clear.
 have PC:SourceKindTableSemantics.SourceKindTableSemantics.pc_source(DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { rewrite Class. destruct Cases as[Case|Case];subst op;reflexivity. }
 have Plain:=compressed op Cases Pattern. have[Tag _]:=CControlSourceTags.CControlSourceTags.actual_tags view op Pattern.
 have[Read _]:=DUTRawRegisterSource.DUTRawRegisterSource.actual_read_contract view false. have[Select _]:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.actual_selection view false.
 rewrite Select /DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected1 PC Plain Tag (CControlSourceTags.CControlSourceTags.register_decoded op _ Cases) in Read.
 rewrite Read. exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ (size_extract 11 7 _)).
Qed.
Theorem immediate op:register_op op ->CControlCaptureDecode.CControlCaptureDecode.O.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->Store.acc 3333%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=>Cases Pattern. have Plain:=compressed op Cases Pattern.
 have Guard:=RVCFamilyGuards.RVCFamilyGuards.guard_implies_class _ _ Pattern.
 have Tag:=DUTRVCImmediateInterpretation.DUTRVCImmediateInterpretation.class_selects_immediate _ _ (CControlCaptureDecode.CControlCaptureDecode.O.row_bound op) Guard.
 have Decode:DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 16.
 { rewrite DUTRVCImmediateInterpretation.DUTRVCImmediateInterpretation.decode_interpretation Tag.
 destruct Cases as[Case|Case];subst op;reflexivity. }
 rewrite(DUTRawDecodedImmediate.DUTRawDecodedImmediate.actual_immediate view false).
 exact(CRegisterControlImmediateLookup.CRegisterControlImmediateLookup.zero_lookup _ Decode Plain).
Qed.
End Actual.
End CRegisterControlSourceFields.
