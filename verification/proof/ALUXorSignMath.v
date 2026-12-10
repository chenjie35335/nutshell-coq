From Coq Require Import ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
Module ALUXorSignMath.
Lemma sign_xor left right:
 size left=size right ->msb(xorB left right)=xorb(msb left)(msb right).
Proof.
 case:(lastP left)=>[|lt lb];case:(lastP right)=>[|rt rb];move=>Width.
 - reflexivity.
 - rewrite size_rcons in Width. discriminate Width.
 - rewrite size_rcons in Width. discriminate Width.
 - have Tail:size lt=size rt by rewrite !size_rcons in Width;injection Width.
   rewrite /xorB /lift0 /lift extzip_zip Width subnn !cats0.
   by rewrite(zip_rcons _ _ Tail)map_rcons !msb_rcons.
Qed.
Lemma sign_extract64 left right:
 size left=64 ->size right=64 ->
 extract 63 63(xorB left right)=[::xorb(msb left)(msb right)].
Proof.
 move=>Left Right.
 have Width:size left=size right by rewrite Left Right.
 have XorSize:size(xorB left right)=64 by rewrite size_xorB Left Right maxnn.
 have Bits:=extract_msb(xorB left right). rewrite XorSize /= in Bits.
 by rewrite Bits(sign_xor left right Width).
Qed.
End ALUXorSignMath.
