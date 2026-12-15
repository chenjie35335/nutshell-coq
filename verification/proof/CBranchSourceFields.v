From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CControlSourceTags CControlSourceKinds CControlCaptureModes CRegisterControlImmediateLookup CSRRegisterSourceKindWord DUTRVCImmediateInterpretation DUTRawDecodedImmediate.
Module CBranchSourceFields.







Definition branch_op op:=op=NutProof.CControlCaptureDecode.CControlCaptureDecode.O.CBEQZ \/ op=NutProof.CControlCaptureDecode.CControlCaptureDecode.O.CBNEZ.
Lemma low_two op word:branch_op op ->NutProof.CControlCaptureDecode.CControlCaptureDecode.O.pattern op word ->low 2 word=[::true;false].
Proof.
 move=>Cases /andP[Pure _]. change ((NutProof.CControlCaptureDecode.CControlCaptureDecode.literal op == low 64 (andB word(NutProof.CControlCaptureDecode.CControlCaptureDecode.mask op)))=true) in Pure.
 have Low:=f_equal(low 2)(elimT eqP Pure).
 have Mask:low 2(NutProof.CControlCaptureDecode.CControlCaptureDecode.mask op)=ones 2 by destruct Cases as[Case|Case];subst op;reflexivity.
 have Literal:low 2(NutProof.CControlCaptureDecode.CControlCaptureDecode.literal op)=[::true;false] by destruct Cases as[Case|Case];subst op;reflexivity.
 rewrite(low_low _ (erefl true:2<=64))DecoderMaskProjection.DecoderMaskProjection.low_andB Mask Literal in Low.
 have And:=andB1(low 2 word). rewrite size_low in And. rewrite And in Low. symmetry. exact Low.
Qed.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem compressed op:branch_op op ->NutProof.CControlCaptureDecode.CControlCaptureDecode.O.pattern op(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->NutProof.DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=true.
Proof. move=>Cases Pattern. by rewrite /NutProof.DUTRawRegisterSource.DUTRawRegisterSource.is_compressed /NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction_word CSRRegisterSourceKindWord.CSRRegisterSourceKindWord.checker_low2 /NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction(low_two op _ Cases Pattern). Qed.
Theorem kinds op:branch_op op ->NutProof.CControlCaptureDecode.CControlCaptureDecode.O.pattern op(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 3349%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 3348%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Cases Pattern Clear. have Class:=CControlSourceKinds.CControlSourceKinds.class_tag view op Pattern Clear.
 have Class1:NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)= 1 by rewrite Class;destruct Cases as[Case|Case];subst op;reflexivity.
 have[Left Right]:=DUTRawSourceKinds.DUTRawSourceKinds.actual_kinds view false.
 rewrite /DUTRawSourceKinds.DUTRawSourceKinds.kind1 Class1 andbF in Left.
 rewrite /DUTRawSourceKinds.DUTRawSourceKinds.kind2 Class1 in Right. exact(conj Left Right).
Qed.
Lemma prime_bits key:size key=3 ->from_nat 4(8+to_nat key)++[::false]=key++[::true;false].
Proof.
 move=>Width. destruct key as[|a[|b[|c[|d rest]]]];try discriminate Width.
 destruct a,b,c;reflexivity.
Qed.
Lemma decoded_prime word:DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.decoded 6 word=cat(extract 9 7 word)(from_nat 2 1).
Proof.
 change((from_nat 4(8+to_nat(LoCircuit.LoCircuit.fit(Fuint 3)(extract 9 7 word))))++[::false]=cat(extract 9 7 word)(from_nat 2 1)).
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 _(size_extract 9 7 _)).
 exact(prime_bits _(size_extract 9 7 _)).
Qed.
Theorem indices op:branch_op op ->NutProof.CControlCaptureDecode.CControlCaptureDecode.O.pattern op(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 3345%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=cat(extract 9 7(NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(from_nat 2 1) /\
 Store.acc 3344%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 5.
Proof.
 move=>Cases Pattern Clear. have Class:=CControlSourceKinds.CControlSourceKinds.class_tag view op Pattern Clear.
 have Class1:NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)= 1 by rewrite Class;destruct Cases as[Case|Case];subst op;reflexivity.
 have Plain:=compressed op Cases Pattern. have[Tag1 Tag2]:=NutProof.CControlSourceTags.CControlSourceTags.actual_tags view op Pattern.
 have T1:NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.rvc_tag false false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=6 by rewrite Tag1;destruct Cases as[Case|Case];subst op;reflexivity.
 have T2:NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.rvc_tag false true(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=0 by rewrite Tag2.
 have[Read1 Read2]:=NutProof.DUTRawRegisterSource.DUTRawRegisterSource.actual_read_contract view false. have[Select1 Select2]:=NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.actual_selection view false.
 rewrite Select1 /NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected1 Class1 Plain T1 decoded_prime in Read1.
 rewrite Select2 /NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected2 Class1 Plain T2 in Read2.
 split.
 - rewrite Read1. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_cat size_extract.
 - rewrite Read2. reflexivity.
Qed.
End Actual.
Print Assumptions kinds.
Print Assumptions indices.
End CBranchSourceFields.
