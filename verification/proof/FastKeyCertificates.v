From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var.

(* Linear-many balanced-tree insertions, instead of a quadratic list uniq.
   The Boolean certificate is executed on the actual AST-derived key list. *)
Fixpoint key_set (keys : seq VarOrder.T) : VS.t :=
  match keys with [::] => VS.empty | key :: rest => VS.add key (key_set rest) end.
Fixpoint fresh_keys (keys : seq VarOrder.T) (seen : VS.t) : bool :=
  match keys with
  | [::] => true
  | key :: rest => ~~ VS.mem key seen && fresh_keys rest (VS.add key seen)
  end.

Lemma key_set_contains keys :
  forall key, List.In key keys -> VS.mem key (key_set keys) = true.
Proof.
  induction keys as [|head rest IH]; intros key Member; [contradiction|].
  destruct Member as [Equal|Member].
  - subst key. apply VS.Lemmas.mem_add2. exact (eqxx head).
  - apply VS.Lemmas.mem_add3. exact (IH key Member).
Qed.

Lemma fresh_keys_sound keys :
  forall seen, fresh_keys keys seen = true ->
  List.NoDup keys /\
  (forall key, List.In key keys -> VS.mem key seen = false).
Proof.
  induction keys as [|head rest IH]; intros seen Scan.
  - split; [constructor|intros key Member; contradiction].
  - cbn [fresh_keys] in Scan.
    case Seen: (VS.mem head seen) in Scan; first discriminate.
    cbn in Scan. destruct (IH _ Scan) as [Unique TailFresh].
    split.
    + constructor; [|exact Unique].
      intro Member. have Self : VS.mem head (VS.add head seen) = true.
      { apply VS.Lemmas.mem_add2. exact (eqxx head). }
      rewrite (TailFresh head Member) in Self. discriminate.
    + intros key Member. destruct Member as [Equal|Member].
      * subst key. exact Seen.
      * case Old: (VS.mem key seen); last reflexivity.
        have Added : VS.mem key (VS.add head seen) = true.
        { apply VS.Lemmas.mem_add3. exact Old. }
        rewrite (TailFresh key Member) in Added. discriminate.
Qed.

Lemma fresh_keys_disjoint keys known :
  fresh_keys keys (key_set known) = true ->
  List.NoDup keys /\
  (forall key, List.In key keys -> ~ List.In key known).
Proof.
  intros Scan. destruct (fresh_keys_sound keys _ Scan) as [Unique Outside].
  split; [exact Unique|]. intros key Member Known.
  have Yes := key_set_contains known key Known.
  rewrite (Outside key Member) in Yes. discriminate.
Qed.

Print Assumptions fresh_keys_disjoint.
