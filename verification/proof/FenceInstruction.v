From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
Module FenceInstruction.
(* The original frontend FENCE mask fixes opcode/funct3 only:
   encoded rd, rs1 and predecessor/successor fields remain arbitrary. *)
Definition fence_mask:bits:=from_nat 32 28799.
Definition fence_literal (_:nat):bits:=from_nat 32 15.
Definition fence_pattern n(word:bits):Prop:=andB(low 32 word)fence_mask=fence_literal n.
Definition ordinary_fence_pattern(word:bits):Prop:=exists n,n<1 /\fence_pattern n word.
End FenceInstruction.
