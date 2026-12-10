From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From NutProof Require MemoryZeroStoreInstruction DecoderMaskProjection.
Module MemoryOrdinaryLoadInstruction.
Definition mask:=MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_mask.
Definition literal funct:=from_nat 32(3+4096*funct).
Definition pattern funct word:Prop:=andB(low 32 word)mask=literal funct.
Definition ordinary word:Prop:=exists funct,funct<7 /\pattern funct word.
Lemma literal_low_two funct:funct<7 ->low 2(literal funct)=[::true;true].
Proof. do 7(case:funct=>[|funct];first by move=>_;vm_compute;reflexivity). by move=>Bad;rewrite !ltnS ltn0 in Bad. Qed.
Lemma normal_low_two funct word:funct<7 ->pattern funct word ->low 2 word=[::true;true].
Proof.
 move=>Bound Pattern. have Low:=f_equal(low 2)Pattern.
 rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB(low_low _ (erefl true:2<=32))(literal_low_two funct Bound)in Low.
 change(andB(low 2 word)(ones 2)=[::true;true])in Low.
 have And:=andB1(low 2 word). rewrite size_low in And. rewrite And in Low. exact Low.
Qed.
End MemoryOrdinaryLoadInstruction.
