From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Module PriorityFoldBounds.
Lemma fold_bounded {A:Type} (condition:A->bool) (value:A->nat) rows bound :
 all (fun row=>value row<bound) rows -> 0<bound ->
 foldr (fun row rest=>if condition row then value row else rest) 0 rows<bound.
Proof.
 elim:rows=>[|row rows IH]; first by move=> _.
 move=> /andP[Head Tail] Positive. simpl.
 destruct (condition row); [exact Head|exact (IH Tail Positive)].
Qed.
End PriorityFoldBounds.
