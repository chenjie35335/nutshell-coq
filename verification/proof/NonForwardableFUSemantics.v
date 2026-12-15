From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ParameterizedRFTransitionCone.
Module NonForwardableFUSemantics.

Definition nonforwardable_code (fu : nat) : Prop := fu = 2 \/ fu = 3 \/ fu = 4.
Lemma fit_fu_code fu : firrtl.LoCircuit.LoCircuit.fit (Fuint 3) (from_nat 3 fu) = from_nat 3 fu.
Proof. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. exact (size_from_nat 3 fu). Qed.
Lemma nonforwardable_neq_forwardable fu bit :
 nonforwardable_code fu ->
 firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.ebinop_op (Bcomp Bneq) (Fuint 3) (Fuint 1)
 (from_nat 3 fu) [::bit]) = [::true].
Proof. move=> [->|[->|->]]; case: bit; reflexivity. Qed.
Lemma fit_one word : firrtl.LoCircuit.LoCircuit.fit (Fuint 1) word = [::lsb word].
Proof.
 destruct word as [|bit tail]; first reflexivity.
 cbn [firrtl.LoCircuit.LoCircuit.fit sizeof_fgtyp].
 have Width : (1 - size (bit::tail) = 0)%nat.
 { change (1 - (size tail).+1 = 0)%nat. by rewrite subSS sub0n. }
 by rewrite Width zext0 take_cons take0.
Qed.
(* The dependency word is arbitrary. Only the actual node's UInt1 types and
   fit are used, so neither a dependency value nor a well-sized operand is
   an extra behavioral premise. *)
Lemma fit_and_false_any_word word :
 firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.ebinop_op Band (Fuint 1) (Fuint 1) word [::false]) = [::false].
Proof.
 rewrite fit_one. cbn [LoFirrtl.ebinop_op]. rewrite !zext0.
 case: word => [|bit tail]; first reflexivity.
 rewrite /andB /lift0 lift_cons. case: bit; reflexivity.
Qed.
Lemma fit_false_and_any_word word :
 firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.ebinop_op Band (Fuint 1) (Fuint 1) [::false] word) = [::false].
Proof.
 rewrite fit_one. cbn [LoFirrtl.ebinop_op]. rewrite !zext0.
 case: word => [|bit tail]; first reflexivity.
 rewrite /andB /lift0 lift_cons. case: bit; reflexivity.
Qed.
Print Assumptions fit_false_and_any_word.
Print Assumptions nonforwardable_neq_forwardable.
Print Assumptions fit_and_false_any_word.
End NonForwardableFUSemantics.
