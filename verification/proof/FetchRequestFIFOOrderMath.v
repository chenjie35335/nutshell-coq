From Coq Require Import List Arith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From NutProof Require FetchRequestQueueJointHistory FetchQueueTaggedFIFO SortedNatAppend.
Module FetchRequestFIFOOrderMath.


Definition request_id(row:option FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.entry):option nat:=
 match row with None=>None|Some entry=>option_map fst(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.request_tag entry)end.
Definition ids rows:=pmap request_id rows.
Lemma ids_cat left right:ids(left++right)=ids left++ids right.
Proof. exact(pmap_cat _ _ _). Qed.
Lemma ids_clear positions:ids(map FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.cleared positions)=[::].
Proof.
 induction positions as[|p positions IH];first reflexivity.
 change(ids(map FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.cleared positions)=[::]). exact IH.
Qed.
Lemma ids_empty head tail maybe:ids(FetchQueueTaggedFIFO.FetchQueueTaggedFIFO.ordered head tail maybe FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.cleared)=[::].
Proof. apply ids_clear. Qed.
Lemma ids_behead_sorted rows:
 StronglySorted Nat.lt(ids rows)->StronglySorted Nat.lt(ids(behead rows)).
Proof.
 destruct rows as[|row rows];first exact(fun H=>H).
 unfold ids. cbn[behead pmap].
 case:(request_id row)=>[id|].
 - move=>Sorted. inversion Sorted;subst. assumption.
 - exact(fun H=>H).
Qed.
Lemma ids_behead_forall(P:nat->Prop)rows:
 List.Forall P(ids rows)->List.Forall P(ids(behead rows)).
Proof.
 destruct rows as[|row rows];first exact(fun H=>H).
 unfold ids. cbn[behead pmap]. case:(request_id row)=>[id|].
 - move=>All. inversion All;subst. assumption.
 - exact(fun H=>H).
Qed.
Lemma all_ids rows(P:nat->Prop):
 (forall row id,List.In row rows ->request_id row=Some id ->P id)->List.Forall P(ids rows).
Proof.
 induction rows as[|row rows IH];move=>All;first constructor.
 unfold ids in *. cbn[pmap]. case Head:(request_id row)=>[id|].
 - constructor.
   + exact(All row id(or_introl Logic.eq_refl)Head).
   + apply IH. move=>other i Member At. exact(All other i(or_intror Member)At).
 - apply IH. move=>other i Member At. exact(All other i(or_intror Member)At).
Qed.
Lemma ordered_member head tail maybe(q:FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.queue)(row:option FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.entry):
 List.In row(FetchQueueTaggedFIFO.FetchQueueTaggedFIFO.ordered head tail maybe q)->exists position,q position=row.
Proof.
 unfold FetchQueueTaggedFIFO.FetchQueueTaggedFIFO.ordered. move=>Member. apply List.in_map_iff in Member.
 have[position[At _]]:=Member. by exists position.
Qed.
Lemma append_sorted rows entry id request:
 StronglySorted Nat.lt(ids rows)->
 List.Forall(fun older=>Nat.lt older id)(ids rows)->FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.request_tag entry=Some(id,request)->
 StronglySorted Nat.lt(ids(rows++[::Some entry])).
Proof.
 move=>Sorted Before Tag. rewrite ids_cat /ids /= /request_id Tag /=.
 exact(SortedNatAppend.SortedNatAppend.sorted_append _ _ Sorted Before).
Qed.
Print Assumptions append_sorted.
End FetchRequestFIFOOrderMath.
