From Coq Require Import Specif.
(* An opaque zero-argument sigma can hide the computation of a proof while
   retaining a constructive equality to that exact proof. No proof irrelevance
   principle is used. This is stronger than the tactic-only Opaque hint. *)
Lemma proof_seal (P:Prop) (p:P) : {q:P | q=p}.
Proof. exists p. reflexivity. Qed.
Print Assumptions proof_seal.
