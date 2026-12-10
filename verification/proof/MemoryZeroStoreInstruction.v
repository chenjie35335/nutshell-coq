From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From NutProof Require ReferenceMemoryZeroWriteInstruction DecoderMaskProjection.
Module MemoryZeroStoreInstruction.
Definition store_mask:bits:=from_nat 32 28799.
Definition store_literal size:bits:=from_nat 32(35+4096*size).
Definition store_pattern size(word:bits):Prop:=andB(low 32 word)store_mask=store_literal size.
Definition ordinary_store_pattern(word:bits):Prop:=exists size,size<4 /\store_pattern size word.
Lemma sb_included word:ReferenceMemoryZeroWriteInstruction.ReferenceMemoryZeroWriteInstruction.sb_pattern word ->ordinary_store_pattern word.
Proof. move=> Pattern. exists 0. split;first reflexivity. exact Pattern. Qed.
Lemma literal_low_two size:size<4 ->low 2(store_literal size)=[::true;true].
Proof. destruct size as[|[|[|[|size]]]];move=>Bound;try discriminate Bound;reflexivity. Qed.
Lemma normal_low_two size word:size<4 ->store_pattern size word ->low 2 word=[::true;true].
Proof.
 move=> Bound Pattern. have Low:=f_equal(low 2)Pattern.
 rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB(low_low _ (erefl true:2<=32))(literal_low_two size Bound)in Low.
 change(andB(low 2 word)(ones 2)=[::true;true])in Low.
 have And:=andB1(low 2 word). rewrite size_low in And. rewrite And in Low. exact Low.
Qed.
Lemma ordinary_low_two word:ordinary_store_pattern word ->low 2 word=[::true;true].
Proof. move=>[size[Bound Pattern]]. exact(normal_low_two size word Bound Pattern). Qed.
Print Assumptions sb_included.
End MemoryZeroStoreInstruction.
