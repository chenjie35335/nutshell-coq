From simplssrlib Require Import Var.
Definition set_repack (original:VS.t) (data:VS.MSet.Raw.t)
 (same:VS.MSet.this original=data) : VS.t :=
 @VS.MSet.Mkt data (eq_rect _ VS.MSet.Raw.Ok (VS.MSet.is_ok original) _ same).
Lemma set_repack_equal original data same : set_repack original data same=original.
Proof. destruct same. destruct original. reflexivity. Qed.
Print Assumptions set_repack_equal.
