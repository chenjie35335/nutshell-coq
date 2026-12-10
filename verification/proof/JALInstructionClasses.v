From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit.
From NutProof Require JALInstructionClassDecode CSRRegisterSourceKindDecode DUTRawSourceKinds DUTDecodedInstructionSources.
Module JALInstructionClasses.
Module D:=DUTClassBitPatternTags.DUTClassBitPatternTags.
Module M:=DUTClassMaskConditions.DUTClassMaskConditions.
Module G:=CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.
Definition mask:=JALInstructionClassDecode.JALInstructionClassDecode.mask.
Definition literal:=JALInstructionClassDecode.JALInstructionClassDecode.literal.
Definition pattern:=JALInstructionClassDecode.JALInstructionClassDecode.pattern.
Lemma mask_size:size mask= 64.
Proof. reflexivity. Qed.
Definition compatible pair:=
 (size(G.mask64(fst pair))== 64) &&
 ((snd pair== 7)||(andB literal(G.mask64(fst pair))!=andB(G.literal64(fst pair))mask)).
Lemma certificate:all compatible(D.pairs false)=true.
Proof. vm_compute. reflexivity. Qed.
Definition chosen:=nth G.default_pair(D.pairs false)21.
Lemma chosen_bound:21<size(D.pairs false).
Proof. vm_compute. reflexivity. Qed.
Lemma chosen_mask:G.mask64(fst chosen)=mask.
Proof. vm_compute. reflexivity. Qed.
Lemma chosen_literal:G.literal64(fst chosen)=literal.
Proof. vm_compute. reflexivity. Qed.
Theorem decoded_class word:pattern word ->D.decode false word= 7.
Proof.
 move=>Pattern. unfold D.decode. apply G.fold_unique.
 - move=>pair Member Match.
   have Cert:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ certificate Member.
   move/andP:Cert=>[/eqP Size /orP[/eqP Tag|Different]];first exact Tag.
   rewrite G.normalized_match in Match.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.matching_cross 64 word mask(G.mask64(fst pair))literal(G.literal64(fst pair))mask_size Size(elimT eqP Pattern)(elimT eqP Match).
   by rewrite Cross eqxx in Different.
 - exists chosen. split.
   + exact(OriginalX0Assertion.nth_list_member _ _ _ _ chosen_bound).
   + rewrite G.normalized_match chosen_mask chosen_literal. exact Pattern.
Qed.
Theorem actual_class {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)second:
 pattern(Store.acc(DUTRawRegisterSource.DUTRawRegisterSource.instruction second)(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc(D.fault_id second)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag second(ActualRegisterLane.ActualRegisterLane.lane_store view)= 7.
Proof.
 move=>Pattern Clear.
 rewrite /DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag /D.effective_class Clear.
 exact(decoded_class _ Pattern).
Qed.
End JALInstructionClasses.
