From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit.
From NutProof Require CSRRegisterSourceKindDecode DUTRawSourceKinds DUTDecodedInstructionSources.
Module MInstructionFamilyDecode.
Module D:=DUTClassBitPatternTags.DUTClassBitPatternTags.
Module M:=DUTClassMaskConditions.DUTClassMaskConditions.
Module G:=CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.
Inductive operation:=OpMUL|OpMULH|OpMULHSU|OpMULHU|OpDIV|OpDIVU|OpREM|OpREMU|OpMULW|OpDIVW|OpDIVUW|OpREMW|OpREMUW.
Definition row op:=match op with
|OpMUL=>50
|OpMULH=>51
|OpMULHSU=>52
|OpMULHU=>53
|OpDIV=>54
|OpDIVU=>55
|OpREM=>56
|OpREMU=>57
|OpMULW=>58
|OpDIVW=>59
|OpDIVUW=>60
|OpREMW=>61
|OpREMUW=>62
end.
Definition function op:=match op with
|OpMUL=>0
|OpMULH=>1
|OpMULHSU=>2
|OpMULHU=>3
|OpDIV=>4
|OpDIVU=>5
|OpREM=>6
|OpREMU=>7
|OpMULW=>8
|OpDIVW=>12
|OpDIVUW=>13
|OpREMW=>14
|OpREMUW=>15
end.
Definition mask:bits:=zext 32 [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true;false;false;false;false;false;false;false;false;false;false;true;true;true;true;true;true;true].
Lemma mask_size:size mask=64.
Proof. vm_compute. reflexivity. Qed.
Definition literal op:bits:=zext 32(match op with
|OpMUL=>[::true;true;false;false;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false]
|OpMULH=>[::true;true;false;false;true;true;false;false;false;false;false;false;true;false;false;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false]
|OpMULHSU=>[::true;true;false;false;true;true;false;false;false;false;false;false;false;true;false;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false]
|OpMULHU=>[::true;true;false;false;true;true;false;false;false;false;false;false;true;true;false;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false]
|OpDIV=>[::true;true;false;false;true;true;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false]
|OpDIVU=>[::true;true;false;false;true;true;false;false;false;false;false;false;true;false;true;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false]
|OpREM=>[::true;true;false;false;true;true;false;false;false;false;false;false;false;true;true;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false]
|OpREMU=>[::true;true;false;false;true;true;false;false;false;false;false;false;true;true;true;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false]
|OpMULW=>[::true;true;false;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false]
|OpDIVW=>[::true;true;false;true;true;true;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false]
|OpDIVUW=>[::true;true;false;true;true;true;false;false;false;false;false;false;true;false;true;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false]
|OpREMW=>[::true;true;false;true;true;true;false;false;false;false;false;false;false;true;true;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false]
|OpREMUW=>[::true;true;false;true;true;true;false;false;false;false;false;false;true;true;true;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false]
end).
Definition pattern op word:Prop:=literal op==low 64(andB word mask)=true.
Definition compatible op pair:=
 (size(G.mask64(fst pair))==64) &&
 ((snd pair==5)||(andB(literal op)(G.mask64(fst pair))!=andB(G.literal64(fst pair))mask)).
Lemma certificate op:all(compatible op)(D.pairs false)=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Definition chosen op:=nth G.default_pair(D.pairs false)(row op).
Lemma chosen_bound op:row op<size(D.pairs false).
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma chosen_mask op:G.mask64(fst(chosen op))=mask.
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma chosen_literal op:G.literal64(fst(chosen op))=literal op.
Proof. destruct op;vm_compute;reflexivity. Qed.
Theorem decoded_class op word:pattern op word ->D.decode false word=5.
Proof.
 move=>Pattern. unfold D.decode. apply G.fold_unique.
 - move=>pair Member Match.
   have Cert:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _(certificate op)Member.
   move/andP:Cert=>[/eqP Size /orP[/eqP Tag|Different]];first exact Tag.
   rewrite G.normalized_match in Match.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.matching_cross 64 word mask(G.mask64(fst pair))(literal op)(G.literal64(fst pair))mask_size Size(elimT eqP Pattern)(elimT eqP Match).
   by rewrite Cross eqxx in Different.
 - exists(chosen op). split.
   + exact(OriginalX0Assertion.nth_list_member _ _ _ _(chosen_bound op)).
   + rewrite G.normalized_match chosen_mask chosen_literal. exact Pattern.
Qed.
Theorem actual_class {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op second:
 pattern op(Store.acc(DUTRawRegisterSource.DUTRawRegisterSource.instruction second)(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc(D.fault_id second)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag second(ActualRegisterLane.ActualRegisterLane.lane_store view)=5.
Proof.
 move=>Pattern Clear.
 rewrite /DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag /D.effective_class Clear.
 exact(decoded_class op _ Pattern).
Qed.
Print Assumptions decoded_class.
Print Assumptions actual_class.
End MInstructionFamilyDecode.
