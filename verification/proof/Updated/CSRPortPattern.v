From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require DecoderMaskProjection.
From NutUpdated Require Import DUTAdd64Cone CSRPortOwnerFlow CSRPortDecode CSRPortALU CSRPortData.
From NutProof Require DecoderMaskLift32.
From NutUpdated Require Import CSRPortOpcode.
Module CSRPortPattern.
Import CSRPortDecode.CSRPortDecode CSRPortOpcode.CSRPortOpcode.
Lemma lift f word :
 opcode (instruction (C.fit (Fuint 64) word)) = literal32 f -> pattern f word.
Proof.
 have Ins : instruction (C.fit (Fuint 64) word) = low 32 word.
 { unfold instruction. rewrite Flow.bottom !dut_fit_uint_low (low_low _ (leqnn 32)).
   exact (low_low _ (Logic.eq_refl true : 32 <= 64)). }
 rewrite Ins.
 change (C.fit (Fuint 32) (andB (zext 0 (low 32 word)) (from_nat 32 28799)) = literal32 f -> pattern f word).
 rewrite zext0 dut_fit_at_width; last by rewrite size_andB size_low size_from_nat.
 move=> Eq. unfold pattern. apply/eqP.
 have Mask: low 64 (from_nat 64 28799) = from_nat 32 28799 ++ zeros 32 by vm_compute.
 rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB Mask
    (DecoderMaskLift32.DecoderMaskLift32.masked64 _ _ (size_low _ _) (size_from_nat _ _))
    (low_low _ (Logic.eq_refl true : 32<=64)) Eq.
 destruct f; vm_compute; reflexivity.
Qed.
Print Assumptions lift.
End CSRPortPattern.
