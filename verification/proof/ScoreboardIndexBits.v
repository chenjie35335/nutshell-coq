From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutProof Require Import ScoreboardSetMaskArithmetic.
Module ScoreboardIndexBits.
Import ScoreboardSetMaskArithmetic.ScoreboardSetMaskArithmetic.
Lemma onehot_at_encoded (rd:bits) index : size rd = 5 -> index < 32 ->
 nth false (onehot rd) index = (rd == from_nat 5 index).
Proof.
 destruct rd as [|a [|b [|c [|d [|e [|f rest]]]]]];
 cbn; move=> Width Bound; try discriminate.
 destruct a,b,c,d,e;
 do 32 (destruct index as [|index]; [vm_compute; reflexivity|]);
 discriminate Bound.
Qed.
Lemma nonzero_encoding index : 0 < index -> index < 32 ->
 from_nat 5 index <> nseq 5 false.
Proof.
 move=> Positive Bound.
 destruct index as [|index]; first discriminate Positive.
 do 31 (destruct index as [|index]; [vm_compute; discriminate|]).
 discriminate Bound.
Qed.
Print Assumptions onehot_at_encoded.
Print Assumptions nonzero_encoding.
End ScoreboardIndexBits.
