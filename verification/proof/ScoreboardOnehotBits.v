From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutProof Require Import ScoreboardSetMaskArithmetic.
Module ScoreboardOnehotBits.
Import ScoreboardSetMaskArithmetic.ScoreboardSetMaskArithmetic.
Lemma onehot_destination (rd:bits) : size rd = 5 ->
 nth false (onehot rd) (to_nat rd) = true.
Proof.
 destruct rd as [|a [|b [|c [|d [|e [|f rest]]]]]];
 cbn; move=> Width; try discriminate.
 destruct a,b,c,d,e; vm_compute; reflexivity.
Qed.
Lemma onehot_bit (rd:bits) index : size rd = 5 -> index < 32 ->
 nth false (onehot rd) index = (index == to_nat rd).
Proof.
 destruct rd as [|a [|b [|c [|d [|e [|f rest]]]]]];
 cbn; move=> Width Bound; try discriminate.
 destruct a,b,c,d,e;
 do 32 (destruct index as [|index]; [vm_compute; reflexivity|]);
 discriminate Bound.
Qed.
Print Assumptions onehot_destination.
Print Assumptions onehot_bit.
End ScoreboardOnehotBits.
