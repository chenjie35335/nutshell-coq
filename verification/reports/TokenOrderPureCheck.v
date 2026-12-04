From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Module Store.
Definition acc (id:nat) (s:nat -> bool) := s id.
End Store.
Definition is_zero (b:bool) := b.
Module T.
Record tokens := Tokens {
 ex_token : option nat;
 wb_token : option nat;
 checker_token : option nat
}.
Definition advance_tokens (k:nat) (s:nat -> bool) (t:tokens) : tokens :=
 Tokens
  (if is_zero (Store.acc (1297) s) then
    if is_zero (Store.acc (8381) s) then
     if is_zero (Store.acc (8324) s) then
      if is_zero (Store.acc (8256) s) then ex_token t else None
     else Some k
    else None
   else None)
  (if is_zero (Store.acc (1297) s) &&
      is_zero (Store.acc (8320) s) &&
      ~~ is_zero (Store.acc (8256) s)
   then ex_token t else None)
  (if is_zero (Store.acc (7922) s) then wb_token t else None).

End T.
Module PureOrderCheck.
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
Definition token_order (k:nat) (last_seen:option nat) (t:T.tokens) : Prop :=
 bounded k last_seen /\
 bounded k (T.ex_token t) /\
 bounded k (T.wb_token t) /\
 bounded k (T.checker_token t) /\
 precedes last_seen (T.ex_token t) /\
 precedes last_seen (T.wb_token t) /\
 precedes last_seen (T.checker_token t) /\
 precedes (T.checker_token t) (T.wb_token t) /\
 precedes (T.checker_token t) (T.ex_token t) /\
 precedes (T.wb_token t) (T.ex_token t).

Definition remember_checker (last_seen:option nat) (t:T.tokens) : option nat :=
 match T.checker_token t with Some id => Some id | None => last_seen end.

(* This is a property of the already implemented ghost update. It holds
   for arbitrary actual stores, so no unproved circuit Step or handshake
   condition is needed here. Validity correspondence is proved separately
   by TokenStep and attached to real execution by TokenHistory. *)
Theorem advance_preserves_token_order k s last_seen t :
 token_order k last_seen t ->
 token_order (S k) (remember_checker last_seen t) (T.advance_tokens k s t).
Proof.
 destruct t as [ex wb checker].
 unfold token_order, remember_checker, T.advance_tokens.
 cbn [T.ex_token T.wb_token T.checker_token].
 move=> Order.
 case: (is_zero (Store.acc (1297) s));
 case: (is_zero (Store.acc (8381) s));
 case: (is_zero (Store.acc (8324) s));
 case: (is_zero (Store.acc (8256) s));
 case: (is_zero (Store.acc (8320) s));
 case: (is_zero (Store.acc (7922) s));
 destruct ex as [ex|]; destruct wb as [wb|];
 destruct checker as [checker|]; destruct last_seen as [last_seen|];
 cbn [T.ex_token T.wb_token T.checker_token bounded precedes andb negb] in *;
 intuition lia.
Qed.

Lemma empty_token_order k : token_order k None (T.Tokens None None None).
Proof. repeat split. Qed.

(* A nonempty checker observed now is later than the last nonempty checker
   recorded before it, including when arbitrarily many bubbles intervened. *)
Theorem checker_after_last_seen k last t old current :
 token_order k last t ->
 last = Some old -> T.checker_token t = Some current -> Nat.lt old current.
Proof.
 move=> [_ [_ [_ [_ [_ [_ [Order _]]]]]]].
 move=> Last Current. by rewrite Last Current in Order.
Qed.

Theorem next_checker_after_current k s last t old current :
 token_order k last t ->
 T.checker_token t = Some old ->
 T.checker_token (T.advance_tokens k s t) = Some current -> Nat.lt old current.
Proof.
 move=> Order Old Current.
 have Next := advance_preserves_token_order k s last t Order.
 apply (checker_after_last_seen (S k) (remember_checker last t)
   (T.advance_tokens k s t) old current Next); last exact Current.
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
 token_order (S k) (remember_checker last t) (T.advance_tokens k s t) /\
 precedes (T.checker_token t) (T.checker_token (T.advance_tokens k s t)).
Proof.
 move=> Order. split; first exact (advance_preserves_token_order k s last t Order).
 case Old: (T.checker_token t) => [old|];
 case Current: (T.checker_token (T.advance_tokens k s t)) => [current|];
 cbn [precedes]; try exact I.
 exact (next_checker_after_current k s last t old current Order Old Current).
Qed.
Print Assumptions advance_preserves_token_order.
Print Assumptions checker_after_last_seen.
Print Assumptions advance_order_and_observation.
End PureOrderCheck.
