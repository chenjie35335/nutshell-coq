From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Firrtl_with_implicit_widths.
From NutProof Require CSRRegisterSourceKindDecode DecoderMaskProjection.
Module CSRReadOnlyReferenceDecodeMath.

Definition operations : seq nat := [::2;3;6;7].
Definition mask32 := from_nat 32 28799.
Definition literal32 op := from_nat 32 (115+4096*op).
Lemma literal_low32 op : List.In op operations -> low 32 (NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.literal op)=literal32 op.
Proof.
 unfold operations. intros [Same|[Same|[Same|[Same|False]]]]; try contradiction;
 subst op; vm_compute; reflexivity.
Qed.
Lemma mask_low32 : low 32 NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.mask=mask32.
Proof. vm_compute. reflexivity. Qed.
Lemma mask32_low : low 32 mask32=mask32.
Proof. unfold mask32. rewrite -{1}(size_from_nat 32 28799). exact (low_size _). Qed.
Theorem pattern32 op word : List.In op operations -> NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op word ->
 andB (low 32 word) mask32=literal32 op.
Proof.
 move=> Class /eqP Pattern. have Project:=f_equal (low 32) Pattern.
 rewrite (literal_low32 op Class) (low_low _ (Logic.eq_refl true : 32<=64))
   DecoderMaskProjection.DecoderMaskProjection.low_andB mask_low32 in Project.
 exact (Logic.eq_sym Project).
Qed.
Lemma exclude_csrrwi op : List.In op operations ->
 LoFirrtl.binop_bcmp Beq (from_nat 15 20595) (literal32 op)=[::false].
Proof.
 unfold operations. intros [Same|[Same|[Same|[Same|False]]]]; try contradiction;
 subst op; vm_compute; reflexivity.
Qed.
Lemma exclude_csrrw op : List.In op operations ->
 LoFirrtl.binop_bcmp Beq (from_nat 13 4211) (literal32 op)=[::false].
Proof.
 unfold operations. intros [Same|[Same|[Same|[Same|False]]]]; try contradiction;
 subst op; vm_compute; reflexivity.
Qed.
Print Assumptions pattern32.
End CSRReadOnlyReferenceDecodeMath.
