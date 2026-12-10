From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From nbits Require Import NBits.
From NutProof Require DecoderMaskProjection.
Module UIntLowMask.
Lemma padded_mask_low m mask word :
 low (size mask + m) (andB word (zext m mask)) = zext m (andB (low (size mask) word) mask).
Proof.
 elim:mask word=>[word|bit mask IH word].
 - rewrite /= zext_nil low0 DecoderMaskProjection.DecoderMaskProjection.andB_nil_right zext_nil.
   rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB low_zeros.
   have Zero:=andB0 (low m word). by rewrite size_low in Zero.
 - case:word=>[|head word].
   + rewrite DecoderMaskProjection.DecoderMaskProjection.andB_nil_left size_zext low_zeros low_nil and0B zext_zero addnC. reflexivity.
   + cbn [size]. rewrite addSn zext_cons andB_cons !low_cons andB_cons IH. reflexivity.
Qed.
Print Assumptions padded_mask_low.
End UIntLowMask.
