From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CSRRegisterSourceKindDecode DecoderMaskProjection CSRReadOnlyReferenceDecodeMath ParameterizedRFTransitionCone.
Module CSRReferenceSourceIndexMath.
Definition operations:=CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations.
Definition literal32 op := from_nat 32 (115+4096*op).
Definition literal_width op := if op==1 then 13 else if (op==2)||(op==3) then 14 else 15.
Lemma literal_low32 op : List.In op operations ->
 low 32 (CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.literal op)=literal32 op.
Proof.
 unfold operations,CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations.
 intros [E|[E|[E|[E|[E|[E|False]]]]]];try contradiction;subst op;vm_compute;reflexivity.
Qed.
Theorem pattern32 op word : List.In op operations ->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op word ->
 andB (low 32 word) CSRReadOnlyReferenceDecodeMath.CSRReadOnlyReferenceDecodeMath.mask32=literal32 op.
Proof.
 move=> Class /eqP Pattern. have Project:=f_equal (low 32) Pattern.
 rewrite (literal_low32 op Class) (low_low _ (Logic.eq_refl true : 32<=64))
 DecoderMaskProjection.DecoderMaskProjection.low_andB CSRReadOnlyReferenceDecodeMath.CSRReadOnlyReferenceDecodeMath.mask_low32 in Project.
 exact (Logic.eq_sym Project).
Qed.
Lemma own_comparison op : List.In op operations ->
 LoFirrtl.binop_bcmp Beq (from_nat (literal_width op) (115+4096*op)) (literal32 op)=[::true].
Proof.
 unfold operations,CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations.
 intros [E|[E|[E|[E|[E|[E|False]]]]]];try contradiction;subst op;vm_compute;reflexivity.
Qed.
Lemma extract20_low word : extract 19 0 word=low 20 word.
Proof.
 unfold extract. change (high 20 (low 20 word)=low 20 word).
 rewrite -{1}(size_low 20 word). exact (high_size _).
Qed.
Lemma nested_source_field word :
 extract 19 15 (LoCircuit.LoCircuit.fit (Fuint 20) (extract 19 0 word))=extract 19 15 word.
Proof.
 rewrite extract20_low ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ (leqnn 20)).
 have Bound:is_true(leq 20 20) by reflexivity.
 rewrite /extract (low_low _ Bound). reflexivity.
Qed.
Print Assumptions pattern32.
Print Assumptions nested_source_field.
End CSRReferenceSourceIndexMath.
