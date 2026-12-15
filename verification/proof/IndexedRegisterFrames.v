From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.

(* Generic positional certificates, independent of any generated circuit. *)
Module IndexedRegisterFrames.


Lemma all_from_indexed (A:Type) (fallback:A) (pred:A -> bool) (ss:seq A) :
 (forall j, Nat.lt j (size ss) -> pred (nth fallback ss j) = true) ->
 all pred ss = true.
Proof.
 induction ss as [|head tail IH]; intro Indexed; first reflexivity.
 have Head : pred head = true.
 { apply (Indexed 0). cbn [size]. lia. }
 have Tail : all pred tail = true.
 { apply IH. intros j Bound.
   have Fact := Indexed (S j).
   cbn [nth] in Fact. apply Fact. cbn [size]. lia. }
 by rewrite /= Head Tail.
Qed.

Lemma outside_except_index_frames (A:Type) (fallback:A) (pred:A -> bool)
 (ss:seq A) (index:nat) :
 (forall j, Nat.lt j (size ss) -> j <> index -> pred (nth fallback ss j) = true) ->
 all pred (take index ss) = true /\ all pred (drop index.+1 ss) = true.
Proof.
 move: index. induction ss as [|head tail IH]; intros index Indexed.
 - destruct index; split; reflexivity.
 - destruct index as [|index].
   + split; first reflexivity.
     rewrite drop_cons drop0.
     apply (all_from_indexed A fallback pred tail). intros j Bound.
     have Fact := Indexed (S j).
     cbn [nth] in Fact. apply Fact; cbn [size]; lia.
   + have Head : pred head = true.
     { apply (Indexed 0); cbn [size]; lia. }
     have TailIndexed : forall j, Nat.lt j (size tail) -> j <> index ->
       pred (nth fallback tail j) = true.
     { intros j Bound Different.
       have Fact := Indexed (S j).
       cbn [nth] in Fact. apply Fact; cbn [size]; lia. }
     have [Before After] := IH index TailIndexed.
     split; last by rewrite drop_cons.
     by rewrite /= Head Before.
Qed.

Lemma outside_after_index_frame (A:Type) (fallback:A) (pred:A -> bool)
 (ss:seq A) (index:nat) :
 (forall j, Nat.lt j (size ss) -> Nat.lt index j -> pred (nth fallback ss j) = true) ->
 all pred (drop index.+1 ss) = true.
Proof.
 move: index. induction ss as [|head tail IH]; intros index Indexed.
 - destruct index; reflexivity.
 - destruct index as [|index].
   + rewrite drop_cons drop0. apply (all_from_indexed A fallback pred tail). intros j Bound.
     have Fact := Indexed (S j).
     cbn [nth] in Fact. apply Fact; cbn [size]; lia.
   + rewrite drop_cons. apply (IH index). intros j Bound Later.
     have Fact := Indexed (S j).
     cbn [nth] in Fact. apply Fact; cbn [size]; lia.
Qed.

Lemma declaration_in_reg_ids (ss:seq firrtl.LoCircuit.LoCircuit.stmt) (reg:freg VarOrder.T) :
 List.In (@Sreg VarOrder.T reg) ss -> rid reg \in firrtl.LoCircuit.LoCircuit.reg_ids ss.
Proof.
 induction ss as [|head tail IH]; simpl; first contradiction.
 intros [Equal|Member].
 - subst head. rewrite /firrtl.LoCircuit.LoCircuit.reg_ids /=. by rewrite in_cons eqxx.
 - have Tail := IH Member.
   destruct head; cbn [firrtl.LoCircuit.LoCircuit.reg_ids flatten map]; try exact Tail.
   by rewrite in_cons Tail orbT.
Qed.

Lemma nth_in_list (A:Type) (fallback:A) (ss:seq A) index :
 Nat.lt index (size ss) -> List.In (nth fallback ss index) ss.
Proof.
 move: index. induction ss as [|head tail IH]; intros index Bound.
 - cbn [size] in Bound. lia.
 - destruct index as [|index].
   + by left.
   + right. apply IH. cbn [size] in Bound. lia.
Qed.
Lemma declaration_at_reg_ids (ss:seq firrtl.LoCircuit.LoCircuit.stmt) (reg:freg VarOrder.T) index :
 Nat.lt index (size ss) ->
 nth (@Sskip VarOrder.T) ss index = @Sreg VarOrder.T reg ->
 rid reg \in firrtl.LoCircuit.LoCircuit.reg_ids ss.
Proof.
 move=> Bound At. apply declaration_in_reg_ids.
 rewrite -At. exact (nth_in_list firrtl.LoCircuit.LoCircuit.stmt (@Sskip VarOrder.T) ss index Bound).
Qed.
Print Assumptions outside_except_index_frames.
Print Assumptions outside_after_index_frame.
Print Assumptions declaration_at_reg_ids.
End IndexedRegisterFrames.
