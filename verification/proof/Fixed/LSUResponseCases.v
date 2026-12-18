From Coq Require Import Bool.
From NutFixed Require Import LSUResponseCone.
Module LSUResponseCases.
(* This is a consequence of the checked ten-node output cone, not a
   replacement specification for the LSU state machine. *)
Lemma normal partial ready valid a b :
 LSUResponseCone.LSUResponseCone.result false false false partial ready valid a b = true ->
 if partial then a = true /\ b = true
 else ready = true /\ valid = true /\ a = false /\ b = true.
Proof.
 destruct partial,ready,valid,a,b; simpl; intros H; try discriminate; repeat split; reflexivity.
Qed.
Lemma wide ready valid a b :
 LSUResponseCone.LSUResponseCone.result false false false false ready valid a b = true ->
 ready = true /\ valid = true /\ a = false /\ b = true.
Proof. exact (normal false ready valid a b). Qed.
Lemma narrow ready valid a b :
 LSUResponseCone.LSUResponseCone.result false false false true ready valid a b = true ->
 a = true /\ b = true.
Proof. exact (normal true ready valid a b). Qed.
Print Assumptions normal.
End LSUResponseCases.
