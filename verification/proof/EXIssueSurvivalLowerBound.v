From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import EXIssueSurvivalWindow.
Module EXIssueSurvivalLowerBound.
Definition lower owner slot := match slot with Some id => Nat.le owner id | None => True end.
Definition all_lower owner tokens := lower owner (EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens) /\ lower owner (EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens) /\ lower owner (EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens).
Lemma pending_before owner k store tokens : owner<>k -> EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k store tokens) -> EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner \/ EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=Some owner.
Proof.
 intros Different [EX|[WB|Checker]]; cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token]in *.
 - destruct(is_zero(Store.acc(1297%num)store));last discriminate EX.
   destruct(is_zero(Store.acc(8381%num)store));last discriminate EX.
   destruct(is_zero(Store.acc(8324%num)store)).
   + destruct(is_zero(Store.acc(8256%num)store));[left;exact EX|discriminate EX].
   + inversion EX;subst;contradiction.
 - destruct(is_zero(Store.acc(1297%num)store)&&is_zero(Store.acc(8320%num)store)&& ~~is_zero(Store.acc(8256%num)store));[left;exact WB|discriminate WB].
 - destruct(is_zero(Store.acc(7922%num)store));[right;exact Checker|discriminate Checker].
Qed.
Lemma advance_partial_lower owner k store tokens : Nat.le owner k -> lower owner(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens) -> lower owner(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k store tokens)) /\ lower owner(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k store tokens)).
Proof.
 intros Bound EX. cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token].
 destruct(is_zero(Store.acc(1297%num)store));destruct(is_zero(Store.acc(8381%num)store));destruct(is_zero(Store.acc(8324%num)store));destruct(is_zero(Store.acc(8256%num)store));destruct(is_zero(Store.acc(8320%num)store));cbn;split;assumption || exact I.
Qed.
Lemma advance_all_lower owner k store tokens : Nat.le owner k -> lower owner(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens) -> lower owner(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens) -> all_lower owner(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k store tokens).
Proof.
 intros Bound EX WB. have [A B]:=advance_partial_lower owner k store tokens Bound EX.
 split;first exact A. split;first exact B.
 cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token]. destruct(is_zero(Store.acc(7922%num)store));[exact WB|exact I].
Qed.
Lemma checker_empty_when_pending owner k last tokens : EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.token_order k last tokens -> all_lower owner tokens -> (EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner \/ EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=Some owner) -> EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=None.
Proof.
 intros Order [_ [_ Lower]] Pending.
 destruct(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens)as[id|]eqn:Slot;last reflexivity.
 destruct Order as[_[_[_[_[_[_[_[CW[CE WE]]]]]]]]].
 rewrite Slot in CW CE. cbn[lower]in Lower.
 destruct Pending as[EX|WB].
 - rewrite EX in CE. cbn[EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.precedes]in CE. exfalso;lia.
 - rewrite WB in CW. cbn[EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.precedes]in CW. exfalso;lia.
Qed.

Print Assumptions checker_empty_when_pending.
End EXIssueSurvivalLowerBound.
