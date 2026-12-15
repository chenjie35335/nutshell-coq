From Coq Require Import Logic.EqdepFacts.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths.

(* Repacking data via equality transports the existing invariant proof.
   No proof irrelevance or axiom is required. Normalize only [this], never
   the invariant proof/history attached by FMapAVL.add. *)
Definition store_repack (original : Store.t) (data : Store.M.Raw.tree BValueType.t)
 (same : Store.M.this original = data) : Store.t :=
 @Store.M.Bst BValueType.t data
  (eq_rect _ (@Store.M.Raw.bst BValueType.t) (Store.M.is_bst original) _ same).
Lemma store_repack_equal original data same : store_repack original data same = original.
Proof. destruct same. destruct original. reflexivity. Qed.
Definition types_repack (original : TE.env) (data : VM.Raw.tree fgtyp)
 (same : VM.this original = data) : TE.env :=
 @VM.Bst fgtyp data
  (eq_rect _ (@VM.Raw.bst fgtyp) (VM.is_bst original) _ same).
Lemma types_repack_equal original data same : types_repack original data same = original.
Proof. destruct same. destruct original. reflexivity. Qed.
Print Assumptions store_repack_equal.
Print Assumptions types_repack_equal.
