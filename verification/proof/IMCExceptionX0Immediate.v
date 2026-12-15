From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require MemoryCanonicalAddress39 DUTImmediatePayloadFormats.
From NutProof Require IMCExceptionReferenceFaultAddress IMCExceptionSystemMemoryRow IMCExceptionSignedImmediateFormat.

Module IMCExceptionX0Immediate.
Import MemoryCanonicalAddress39.MemoryCanonicalAddress39.
Import DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.
Import IMCExceptionSystemMemoryRow.IMCExceptionSystemMemoryRow.
Import IMCExceptionReferenceFaultAddress.IMCExceptionReferenceFaultAddress.
Local Opaque Store.acc TE.vtyp.

(* A trap with rs1=x0 uses a signed 12-bit displacement. Its upper
   25 bits already agree with bit 38 for every I- and S-immediate. *)
Lemma from_sign word : size word=39 -> canonical(sext 25 word).
Proof.
 move=>Width. change(IMCExceptionSignedImmediateFormat.IMCExceptionSignedImmediateFormat.canonical39(sext 25 word)).
 exact(IMCExceptionSignedImmediateFormat.IMCExceptionSignedImmediateFormat.from_sign word Width).
Qed.
Lemma from_payload payload : size payload = 12 -> canonical(sext 52 payload).
Proof.
 move=>Width. change(IMCExceptionSignedImmediateFormat.IMCExceptionSignedImmediateFormat.canonical39(sext 52 payload)).
 exact(IMCExceptionSignedImmediateFormat.IMCExceptionSignedImmediateFormat.from_payload payload Width).
Qed.

Definition displacement i word :=
 if writes i then normal_s word else normal_i word.
Lemma signed_format i word : canonical (displacement i word).
Proof.
 rewrite /displacement. case:(writes i);apply from_payload.
 - by rewrite /normal_s_payload size_cat !size_extract.
 - by rewrite /normal_i_payload size_extract.
Qed.

Lemma add_zero word :
 low 64(LoFirrtl.addB_ext (zeros 64) word)=low 64 word.
Proof.
 apply to_Zpos_inj_ss;first by rewrite !size_low.
 by rewrite -!to_Zpos_mod_pow2 LoFirrtl.to_Zpos_addB_ext to_Zpos_zeros Z.add_0_l.
Qed.

Theorem address s i word :
 Store.acc 20102%num s=zeros 64 ->
 Store.acc 23896%num s=displacement i word ->
 effective s=displacement i word.
Proof.
 move=>Base Imm. have [Width _]:=signed_format i word.
 have Same:low 64(displacement i word)=displacement i word by rewrite -Width low_size.
 have Zero:low 64(zeros 64)=zeros 64 by reflexivity.
 by rewrite /effective Base Imm Zero Same add_zero Same.
Qed.

Definition unaligned i word :=
 is_zero (low (width_code i) (displacement i word))=false.

Theorem triggers s i word :
 memory i -> effective s=displacement i word ->
 unaligned i word -> sum_condition i s.
Proof.
 move=>Mem Eq Bad. rewrite /unaligned -Eq in Bad.
 destruct i;cbn [memory width_code] in Mem,Bad;try contradiction;
 first [rewrite (@low_as_extract 1 _ Logic.eq_refl) in Bad
       |rewrite (@low_as_extract 2 _ Logic.eq_refl) in Bad
       |rewrite (@low_as_extract 3 _ Logic.eq_refl) in Bad];exact Bad.
Qed.
End IMCExceptionX0Immediate.
