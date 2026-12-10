From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutProof Require CSRDelegationReservedBitsMath.
Module CSRProofSupportMscratchCoveredRMWMath.
(* The condition constrains lost OLD bits and the operand, not a cross-side
   target value or an asserted RMW result.  Read inclusion is a derived fact
   for the actual XLEN read cone and is not an operating-domain assumption. *)
Definition read_subset (old read:bits) := andB read (invB old)=zeros 64.
Definition discarded_covered (old read operand:bits) := andB (andB old (invB read)) (invB operand)=zeros 64.
Lemma nth_zeros_any n index : nth false (zeros n) index=false.
Proof. rewrite /zeros nth_nseq. by case:(index<n). Qed.
Lemma nth_inv_inside word index : index<size word -> nth false (invB word) index=~~nth false word index.
Proof.
 elim:word index=>[|b word IH] [|index] Bound //=.
 exact (IH index Bound).
Qed.
Lemma covered_boolean old read operand : read && ~~old=false -> old && ~~read && ~~operand=false ->
 (old || operand=read || operand) /\ (old && ~~operand=read && ~~operand).
Proof. by case:old;case:read;case:operand. Qed.
Lemma covered_bit old read operand index :
 size old=64 -> size read=64 -> size operand=64 -> index<64 ->
 read_subset old read -> discarded_covered old read operand ->
 (nth false old index || nth false operand index=nth false read index || nth false operand index) /\
 (nth false old index && ~~nth false operand index=nth false read index && ~~nth false operand index).
Proof.
 move=> WO WR WS Bound Subset Covered.
 have BO:index<size old by rewrite WO.
 have BR:index<size read by rewrite WR.
 have BS:index<size operand by rewrite WS.
 have S:=f_equal (fun word=>nth false word index) Subset.
 have K:=f_equal (fun word=>nth false word index) Covered.
 unfold read_subset in Subset. unfold discarded_covered in Covered.
 change (nth false (andB read (invB old)) index=nth false (zeros 64) index) in S.
 change (nth false (andB (andB old (invB read)) (invB operand)) index=nth false (zeros 64) index) in K.
 rewrite CSRDelegationReservedBitsMath.CSRDelegationReservedBitsMath.nth_and (nth_inv_inside old index BO) nth_zeros_any in S.
 rewrite !CSRDelegationReservedBitsMath.CSRDelegationReservedBitsMath.nth_and (nth_inv_inside read index BR) (nth_inv_inside operand index BS) nth_zeros_any in K.
 exact (covered_boolean _ _ _ S K).
Qed.
Theorem covered_rmw old read operand :
 size old=64 -> size read=64 -> size operand=64 -> read_subset old read -> discarded_covered old read operand ->
 orB old operand=orB read operand /\ andB old (invB operand)=andB read (invB operand).
Proof.
 move=> WO WR WS Subset Covered. split.
 - apply (@eq_from_nth _ false);first by rewrite !size_orB WO WR WS.
   move=> index Bound. rewrite size_orB WO WS maxnn in Bound.
   rewrite !CSRDelegationReservedBitsMath.CSRDelegationReservedBitsMath.nth_or.
   exact (proj1 (covered_bit old read operand index WO WR WS Bound Subset Covered)).
 - apply (@eq_from_nth _ false);first by rewrite !size_andB !size_invB WO WR WS.
   move=> index Bound. rewrite size_andB size_invB WO WS maxnn in Bound.
   have BS:index<size operand by rewrite WS.
   rewrite !CSRDelegationReservedBitsMath.CSRDelegationReservedBitsMath.nth_and (nth_inv_inside operand index BS).
   exact (proj2 (covered_bit old read operand index WO WR WS Bound Subset Covered)).
Qed.
Print Assumptions covered_rmw.
End CSRProofSupportMscratchCoveredRMWMath.
