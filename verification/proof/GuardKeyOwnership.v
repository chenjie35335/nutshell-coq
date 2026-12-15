From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var.
From NutProof Require Import FastKeyCertificates FastLoEvaluation.

Lemma guard_fast_unique_sound keys : fast_uniq keys = true -> List.NoDup keys.
Proof. rewrite fast_uniq_correct. exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.uniq_implies_NoDup keys). Qed.
Lemma guard_nodup_fast_unique keys : List.NoDup keys -> fast_uniq keys = true.
Proof.
 rewrite fast_uniq_correct. elim: keys => [|head tail IH]; first reflexivity.
 move=> Unique. inversion Unique as [|first rest Absent TailUnique]; subst.
 apply/andP. split; [|exact (IH TailUnique)].
 apply/negP => Member. exact (Absent (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in head tail Member)).
Qed.
Lemma guard_nodup_append {A : Type} (left right : seq A) :
 List.NoDup left -> List.NoDup right ->
 (forall key, List.In key left -> ~ List.In key right) -> List.NoDup (left ++ right).
Proof.
 move=> Unique. induction Unique as [|head tail Absent Unique IH]; intros Right Separate; simpl.
 - exact Right.
 - constructor.
   + move=> Member. apply List.in_app_iff in Member as [Member|Member].
     * exact (Absent Member).
     * exact (Separate head (or_introl Logic.eq_refl) Member).
   + apply IH; [exact Right|]. move=> key Member.
     exact (Separate key (or_intror Member)).
Qed.
Definition guard_owned_range (owner : VarOrder.T -> VarOrder.T) lower upper keys : Prop :=
 List.NoDup keys /\
 forall key, List.In key keys -> N.le lower (owner key) /\ N.lt (owner key) upper.
Lemma guard_owned_leaf owner label keys :
 fast_uniq keys = true -> all (fun key => owner key == label) keys = true ->
 guard_owned_range owner label (N.succ label) keys.
Proof.
 move=> Unique Owners. split; [exact (guard_fast_unique_sound keys Unique)|].
 move=> key Member.
 have Same := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member VarOrder.T (fun key => owner key == label) keys key Owners Member.
 move/eqP: Same => Same. rewrite Same. split; [apply N.le_refl|apply N.lt_succ_diag_r].
Qed.
Lemma guard_owned_join owner lower middle upper left right :
 N.leb lower middle = true -> N.leb middle upper = true ->
 guard_owned_range owner lower middle left ->
 guard_owned_range owner middle upper right ->
 guard_owned_range owner lower upper (left ++ right).
Proof.
 move=> Low High [LeftUnique LeftRange] [RightUnique RightRange].
 apply N.leb_le in Low. apply N.leb_le in High.
 split.
 - apply guard_nodup_append; [exact LeftUnique|exact RightUnique|].
   move=> key InLeft InRight. have L := LeftRange key InLeft. have R := RightRange key InRight. lia.
 - move=> key Member. apply List.in_app_iff in Member as [Member|Member].
   + have L := LeftRange key Member. lia.
   + have R := RightRange key Member. lia.
Qed.
Print Assumptions guard_nodup_fast_unique.
Print Assumptions guard_owned_leaf.
Print Assumptions guard_owned_join.
