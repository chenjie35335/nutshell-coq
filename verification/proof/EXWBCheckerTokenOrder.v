From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths.
From NutProof Require Import EXWBCheckerTokenStep.
Module EXWBCheckerTokenOrder.

Definition bounded (k:nat) (slot:option nat) : Prop :=
 match slot with Some id => Nat.lt id k | None => True end.
Definition precedes (older younger:option nat) : Prop :=
 match older, younger with
 | Some old, Some young => Nat.lt old young
 | _, _ => True
 end.

(* last_seen records the most recent checker identity STRICTLY BEFORE the
   current observation. This means a nonempty checker slot (actual 9772
   valid when TokenStep correspondence holds), not an original assertion
   enable or an architectural retirement event. Reset can suppress reference
   updates; that event bridge remains separate. last_seen persists across
   bubbles and reset/flush gaps.
   All pairwise slot comparisons are intentional: checker<EX is required
   even when the intermediate WB slot is empty. *)
Definition token_order (k:nat) (last_seen:option nat) (t:EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens) : Prop :=
 bounded k last_seen /\
 bounded k (EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token t) /\
 bounded k (EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token t) /\
 bounded k (EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token t) /\
 precedes last_seen (EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token t) /\
 precedes last_seen (EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token t) /\
 precedes last_seen (EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token t) /\
 precedes (EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token t) (EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token t) /\
 precedes (EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token t) (EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token t) /\
 precedes (EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token t) (EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token t).

Definition remember_checker (last_seen:option nat) (t:EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens) : option nat :=
 match EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token t with Some id => Some id | None => last_seen end.

(* This is a property of the already implemented ghost update. It holds
   for arbitrary actual stores, so no unproved circuit Step or handshake
   condition is needed here. Validity correspondence is proved separately
   by TokenStep and attached to real execution by TokenHistory. *)
Theorem advance_preserves_token_order k s last_seen t :
 token_order k last_seen t ->
 token_order (S k) (remember_checker last_seen t) (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k s t).
Proof.
 destruct t as [ex wb checker].
 unfold token_order, remember_checker, EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens.
 cbn [EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token].
 move=> Order.
 case: (is_zero (Store.acc (1297%num) s));
 case: (is_zero (Store.acc (8381%num) s));
 case: (is_zero (Store.acc (8324%num) s));
 case: (is_zero (Store.acc (8256%num) s));
 case: (is_zero (Store.acc (8320%num) s));
 case: (is_zero (Store.acc (7922%num) s));
 destruct ex as [ex|]; destruct wb as [wb|];
 destruct checker as [checker|]; destruct last_seen as [last_seen|];
 cbn [EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token bounded precedes andb negb] in *;
 intuition lia.
Qed.

Lemma empty_token_order k : token_order k None (EXWBCheckerTokenStep.EXWBCheckerTokenStep.Tokens None None None).
Proof. repeat split. Qed.

(* A nonempty checker observed now is later than the last nonempty checker
   recorded before it, including when arbitrarily many bubbles intervened. *)
Theorem checker_after_last_seen k last t old current :
 token_order k last t ->
 last = Some old -> EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token t = Some current -> Nat.lt old current.
Proof.
 move=> [_ [_ [_ [_ [_ [_ [Order _]]]]]]].
 move=> Last Current. by rewrite Last Current in Order.
Qed.

Theorem next_checker_after_current k s last t old current :
 token_order k last t ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token t = Some old ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k s t) = Some current -> Nat.lt old current.
Proof.
 move=> Order Old Current.
 have Next := advance_preserves_token_order k s last t Order.
 apply (checker_after_last_seen (S k) (remember_checker last t)
   (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k s t) old current Next); last exact Current.
 by unfold remember_checker; rewrite Old.
Qed.

(* One-step packaging exposes the remembered last identity. A real-history
   induction updates last_seen with this value on every edge. Repeated
   checker_after_last_seen then proves strict increase of the filtered
   nonempty observation sequence, rather than only adjacent-cycle increase.
   This file does not itself establish that the ghost trace is a hardware
   execution or that token payloads implement ISA effects. *)
Theorem advance_order_and_observation k s last t :
 token_order k last t ->
 token_order (S k) (remember_checker last t) (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k s t) /\
 precedes (EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token t) (EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k s t)).
Proof.
 move=> Order. split; first exact (advance_preserves_token_order k s last t Order).
 case Old: (EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token t) => [old|];
 case Current: (EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k s t)) => [current|];
 cbn [precedes]; try exact I.
 exact (next_checker_after_current k s last t old current Order Old Current).
Qed.
Print Assumptions advance_preserves_token_order.
Print Assumptions checker_after_last_seen.
Print Assumptions advance_order_and_observation.
End EXWBCheckerTokenOrder.
