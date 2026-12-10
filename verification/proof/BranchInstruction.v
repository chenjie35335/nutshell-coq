From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutProof Require DecoderMaskProjection.
Module BranchInstruction.
Definition branch_mask:bits:=from_nat 32 28799.
Definition funct3 n:=nth 0 [::0;1;4;5;6;7] n.
Definition branch_literal n:bits:=from_nat 32(99+4096*funct3 n).
Definition branch_pattern n(word:bits):Prop:=andB(low 32 word)branch_mask=branch_literal n.
Definition ordinary_branch_pattern(word:bits):Prop:=exists n,n<6 /\branch_pattern n word.
End BranchInstruction.
