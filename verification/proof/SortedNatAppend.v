From Coq Require Import List Arith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Module SortedNatAppend.
Lemma sorted_append xs id:
 StronglySorted Nat.lt xs ->List.Forall(fun x=>Nat.lt x id)xs ->StronglySorted Nat.lt(xs++[::id]).
Proof.
 move=>Sorted. induction Sorted as[|x xs Sorted IH Greater];move=>Below;cbn.
 - constructor;constructor.
 - inversion Below as[|a l Head Tail];subst.
   constructor;first exact(IH Tail).
   apply List.Forall_app. split;first exact Greater.
   constructor;[exact Head|constructor].
Qed.
Print Assumptions sorted_append.
End SortedNatAppend.
