From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutProof Require DUTMemoryStoreFormatData.
Module MemoryStoreNarrowFormat.
(* Condition concerns the value written by the ISA store, not a checker output.
   Upper source-register bits remain arbitrary. *)
Definition narrow_zero a b (word:bits):Prop:=
 a && b=false /\ extract (if b then 31 else if a then 15 else 7) 0 word=
 zeros(if b then 32 else if a then 16 else 8).
Theorem zero_format a b word:narrow_zero a b word ->
 DUTMemoryStoreFormatData.DUTMemoryStoreFormatData.format a b word=zeros 64.
Proof.
 destruct a,b;move=>[NotBoth Low];try discriminate;
 rewrite /DUTMemoryStoreFormatData.DUTMemoryStoreFormatData.format Low;
 vm_compute;reflexivity.
Qed.
Print Assumptions zero_format.
End MemoryStoreNarrowFormat.
