From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTFunctionPriorityLane1 DUTFUPriorityLane1.
Module DUTFunctionFUDomainLane1.
Definition atomic_guards : seq VarOrder.T := [::49486%num;49488%num;49490%num;49492%num;49494%num;49496%num;49498%num;49500%num;49502%num;49504%num;49506%num;49508%num;49510%num].
Definition atomic_disabled (store:Store.t) := forall guard, List.In guard atomic_guards -> is_zero(Store.acc guard store)=true.
Lemma pair_49521_49646 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49646 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49521 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49646, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49521.
 destruct (is_zero(Store.acc (49523%num) store)).
 - intro Match. discriminate Match.
 - intro Match. discriminate Match.
Qed.
Lemma pair_49519_49645 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49645 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49519 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49645, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49519.
 destruct (is_zero(Store.acc (49522%num) store)).
 - intro Match. exact(pair_49521_49646 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49517_49644 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49644 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49517 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49644, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49517.
 destruct (is_zero(Store.acc (49520%num) store)).
 - intro Match. exact(pair_49519_49645 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49515_49643 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49643 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49515 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49643, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49515.
 destruct (is_zero(Store.acc (49518%num) store)).
 - intro Match. exact(pair_49517_49644 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49513_49642 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49642 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49513 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49642, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49513.
 destruct (is_zero(Store.acc (49516%num) store)).
 - intro Match. exact(pair_49515_49643 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49511_49641 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49641 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49511 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49641, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49511.
 destruct (is_zero(Store.acc (49514%num) store)).
 - intro Match. exact(pair_49513_49642 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49509_49640 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49640 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49509 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49640, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49509.
 destruct (is_zero(Store.acc (49512%num) store)).
 - intro Match. exact(pair_49511_49641 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49507_49639 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49639 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49507 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49639, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49507.
 rewrite (Disabled (49510%num) ltac:(cbn [atomic_guards List.In];tauto)).
 intro Match. exact(pair_49509_49640 store Disabled Match).
Qed.
Lemma pair_49505_49638 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49638 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49505 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49638, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49505.
 rewrite (Disabled (49508%num) ltac:(cbn [atomic_guards List.In];tauto)).
 intro Match. exact(pair_49507_49639 store Disabled Match).
Qed.
Lemma pair_49503_49637 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49637 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49503 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49637, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49503.
 rewrite (Disabled (49506%num) ltac:(cbn [atomic_guards List.In];tauto)).
 intro Match. exact(pair_49505_49638 store Disabled Match).
Qed.
Lemma pair_49501_49636 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49636 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49501 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49636, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49501.
 rewrite (Disabled (49504%num) ltac:(cbn [atomic_guards List.In];tauto)).
 intro Match. exact(pair_49503_49637 store Disabled Match).
Qed.
Lemma pair_49499_49635 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49635 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49499 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49635, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49499.
 rewrite (Disabled (49502%num) ltac:(cbn [atomic_guards List.In];tauto)).
 intro Match. exact(pair_49501_49636 store Disabled Match).
Qed.
Lemma pair_49497_49634 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49634 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49497 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49634, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49497.
 rewrite (Disabled (49500%num) ltac:(cbn [atomic_guards List.In];tauto)).
 intro Match. exact(pair_49499_49635 store Disabled Match).
Qed.
Lemma pair_49495_49633 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49633 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49495 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49633, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49495.
 rewrite (Disabled (49498%num) ltac:(cbn [atomic_guards List.In];tauto)).
 intro Match. exact(pair_49497_49634 store Disabled Match).
Qed.
Lemma pair_49493_49632 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49632 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49493 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49632, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49493.
 rewrite (Disabled (49496%num) ltac:(cbn [atomic_guards List.In];tauto)).
 intro Match. exact(pair_49495_49633 store Disabled Match).
Qed.
Lemma pair_49491_49631 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49631 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49491 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49631, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49491.
 rewrite (Disabled (49494%num) ltac:(cbn [atomic_guards List.In];tauto)).
 intro Match. exact(pair_49493_49632 store Disabled Match).
Qed.
Lemma pair_49489_49630 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49630 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49489 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49630, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49489.
 rewrite (Disabled (49492%num) ltac:(cbn [atomic_guards List.In];tauto)).
 intro Match. exact(pair_49491_49631 store Disabled Match).
Qed.
Lemma pair_49487_49629 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49629 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49487 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49629, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49487.
 rewrite (Disabled (49490%num) ltac:(cbn [atomic_guards List.In];tauto)).
 intro Match. exact(pair_49489_49630 store Disabled Match).
Qed.
Lemma pair_49485_49628 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49628 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49485 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49628, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49485.
 rewrite (Disabled (49488%num) ltac:(cbn [atomic_guards List.In];tauto)).
 intro Match. exact(pair_49487_49629 store Disabled Match).
Qed.
Lemma pair_49483_49627 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49627 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49483 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49627, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49483.
 rewrite (Disabled (49486%num) ltac:(cbn [atomic_guards List.In];tauto)).
 intro Match. exact(pair_49485_49628 store Disabled Match).
Qed.
Lemma pair_49481_49626 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49626 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49481 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49626, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49481.
 destruct (is_zero(Store.acc (49484%num) store)).
 - intro Match. exact(pair_49483_49627 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49479_49625 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49625 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49479 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49625, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49479.
 destruct (is_zero(Store.acc (49482%num) store)).
 - intro Match. exact(pair_49481_49626 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49477_49624 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49624 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49477 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49624, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49477.
 destruct (is_zero(Store.acc (49480%num) store)).
 - intro Match. exact(pair_49479_49625 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49475_49623 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49623 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49475 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49623, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49475.
 destruct (is_zero(Store.acc (49478%num) store)).
 - intro Match. exact(pair_49477_49624 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49473_49622 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49622 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49473 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49622, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49473.
 destruct (is_zero(Store.acc (49476%num) store)).
 - intro Match. exact(pair_49475_49623 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49471_49621 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49621 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49471 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49621, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49471.
 destruct (is_zero(Store.acc (49474%num) store)).
 - intro Match. exact(pair_49473_49622 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49469_49620 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49620 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49469 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49620, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49469.
 destruct (is_zero(Store.acc (49472%num) store)).
 - intro Match. exact(pair_49471_49621 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49467_49619 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49619 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49467 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49619, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49467.
 destruct (is_zero(Store.acc (49470%num) store)).
 - intro Match. exact(pair_49469_49620 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_49465_49618 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49618 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49465 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49618, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49465.
 destruct (is_zero(Store.acc (49468%num) store)).
 - intro Match. exact(pair_49467_49619 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_49463_49617 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49617 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49463 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49617, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49463.
 destruct (is_zero(Store.acc (49466%num) store)).
 - intro Match. exact(pair_49465_49618 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49461_49616 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49616 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49461 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49616, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49461.
 destruct (is_zero(Store.acc (49464%num) store)).
 - intro Match. exact(pair_49463_49617 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49459_49615 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49615 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49459 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49615, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49459.
 destruct (is_zero(Store.acc (49462%num) store)).
 - intro Match. exact(pair_49461_49616 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49457_49614 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49614 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49457 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49614, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49457.
 destruct (is_zero(Store.acc (49460%num) store)).
 - intro Match. exact(pair_49459_49615 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49455_49613 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49613 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49455 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49613, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49455.
 destruct (is_zero(Store.acc (49458%num) store)).
 - intro Match. exact(pair_49457_49614 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49453_49612 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49612 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49453 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49612, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49453.
 destruct (is_zero(Store.acc (49456%num) store)).
 - intro Match. exact(pair_49455_49613 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_49451_49611 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49611 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49451 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49611, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49451.
 destruct (is_zero(Store.acc (49454%num) store)).
 - intro Match. exact(pair_49453_49612 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_49449_49610 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49610 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49449 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49610, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49449.
 destruct (is_zero(Store.acc (49452%num) store)).
 - intro Match. exact(pair_49451_49611 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49447_49609 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49609 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49447 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49609, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49447.
 destruct (is_zero(Store.acc (49450%num) store)).
 - intro Match. exact(pair_49449_49610 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49445_49608 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49608 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49445 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49608, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49445.
 destruct (is_zero(Store.acc (49448%num) store)).
 - intro Match. exact(pair_49447_49609 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49443_49607 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49607 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49443 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49607, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49443.
 destruct (is_zero(Store.acc (49446%num) store)).
 - intro Match. exact(pair_49445_49608 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49441_49606 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49606 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49441 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49606, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49441.
 destruct (is_zero(Store.acc (49444%num) store)).
 - intro Match. exact(pair_49443_49607 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49439_49605 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49605 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49439 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49605, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49439.
 destruct (is_zero(Store.acc (49442%num) store)).
 - intro Match. exact(pair_49441_49606 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49437_49604 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49604 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49437 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49604, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49437.
 destruct (is_zero(Store.acc (49440%num) store)).
 - intro Match. exact(pair_49439_49605 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49435_49603 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49603 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49435 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49603, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49435.
 destruct (is_zero(Store.acc (49438%num) store)).
 - intro Match. exact(pair_49437_49604 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49433_49602 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49602 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49433 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49602, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49433.
 destruct (is_zero(Store.acc (49436%num) store)).
 - intro Match. exact(pair_49435_49603 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49431_49601 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49601 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49431 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49601, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49431.
 destruct (is_zero(Store.acc (49434%num) store)).
 - intro Match. exact(pair_49433_49602 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49429_49600 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49600 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49429 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49600, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49429.
 destruct (is_zero(Store.acc (49432%num) store)).
 - intro Match. exact(pair_49431_49601 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49427_49599 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49599 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49427 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49599, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49427.
 destruct (is_zero(Store.acc (49430%num) store)).
 - intro Match. exact(pair_49429_49600 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49425_49598 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49598 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49425 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49598, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49425.
 destruct (is_zero(Store.acc (49428%num) store)).
 - intro Match. exact(pair_49427_49599 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49423_49597 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49597 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49423 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49597, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49423.
 destruct (is_zero(Store.acc (49426%num) store)).
 - intro Match. exact(pair_49425_49598 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49421_49596 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49596 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49421 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49596, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49421.
 destruct (is_zero(Store.acc (49424%num) store)).
 - intro Match. exact(pair_49423_49597 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49419_49595 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49595 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49419 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49595, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49419.
 destruct (is_zero(Store.acc (49422%num) store)).
 - intro Match. exact(pair_49421_49596 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49417_49594 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49594 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49417 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49594, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49417.
 destruct (is_zero(Store.acc (49420%num) store)).
 - intro Match. exact(pair_49419_49595 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49415_49593 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49593 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49415 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49593, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49415.
 destruct (is_zero(Store.acc (49418%num) store)).
 - intro Match. exact(pair_49417_49594 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49413_49592 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49592 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49413 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49592, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49413.
 destruct (is_zero(Store.acc (49416%num) store)).
 - intro Match. exact(pair_49415_49593 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49411_49591 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49591 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49411 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49591, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49411.
 destruct (is_zero(Store.acc (49414%num) store)).
 - intro Match. exact(pair_49413_49592 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_49409_49590 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49590 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49409 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49590, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49409.
 destruct (is_zero(Store.acc (49412%num) store)).
 - intro Match. exact(pair_49411_49591 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_49407_49589 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49589 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49407 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49589, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49407.
 destruct (is_zero(Store.acc (49410%num) store)).
 - intro Match. exact(pair_49409_49590 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_49405_49588 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49588 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49405 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49588, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49405.
 destruct (is_zero(Store.acc (49408%num) store)).
 - intro Match. exact(pair_49407_49589 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_49403_49587 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49587 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49403 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49587, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49403.
 destruct (is_zero(Store.acc (49406%num) store)).
 - intro Match. exact(pair_49405_49588 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49401_49586 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49586 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49401 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49586, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49401.
 destruct (is_zero(Store.acc (49404%num) store)).
 - intro Match. exact(pair_49403_49587 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49399_49585 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49585 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49399 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49585, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49399.
 destruct (is_zero(Store.acc (49402%num) store)).
 - intro Match. exact(pair_49401_49586 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49397_49584 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49584 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49397 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49584, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49397.
 destruct (is_zero(Store.acc (49400%num) store)).
 - intro Match. exact(pair_49399_49585 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49395_49583 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49583 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49395 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49583, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49395.
 destruct (is_zero(Store.acc (49398%num) store)).
 - intro Match. exact(pair_49397_49584 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49393_49582 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49582 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49393 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49582, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49393.
 destruct (is_zero(Store.acc (49396%num) store)).
 - intro Match. exact(pair_49395_49583 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49391_49581 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49581 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49391 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49581, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49391.
 destruct (is_zero(Store.acc (49394%num) store)).
 - intro Match. exact(pair_49393_49582 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49389_49580 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49580 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49389 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49580, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49389.
 destruct (is_zero(Store.acc (49392%num) store)).
 - intro Match. exact(pair_49391_49581 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49387_49579 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49579 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49387 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49579, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49387.
 destruct (is_zero(Store.acc (49390%num) store)).
 - intro Match. exact(pair_49389_49580 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49385_49578 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49578 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49385 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49578, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49385.
 destruct (is_zero(Store.acc (49388%num) store)).
 - intro Match. exact(pair_49387_49579 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49383_49577 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49577 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49383 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49577, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49383.
 destruct (is_zero(Store.acc (49386%num) store)).
 - intro Match. exact(pair_49385_49578 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49381_49576 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49576 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49381 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49576, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49381.
 destruct (is_zero(Store.acc (49384%num) store)).
 - intro Match. exact(pair_49383_49577 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49379_49575 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49575 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49379 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49575, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49379.
 destruct (is_zero(Store.acc (49382%num) store)).
 - intro Match. exact(pair_49381_49576 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49377_49574 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49574 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49377 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49574, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49377.
 destruct (is_zero(Store.acc (49380%num) store)).
 - intro Match. exact(pair_49379_49575 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49375_49573 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49573 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49375 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49573, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49375.
 destruct (is_zero(Store.acc (49378%num) store)).
 - intro Match. exact(pair_49377_49574 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49373_49572 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49572 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49373 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49572, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49373.
 destruct (is_zero(Store.acc (49376%num) store)).
 - intro Match. exact(pair_49375_49573 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49371_49571 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49571 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49371 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49571, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49371.
 destruct (is_zero(Store.acc (49374%num) store)).
 - intro Match. exact(pair_49373_49572 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_49369_49570 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49570 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49369 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49570, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49369.
 destruct (is_zero(Store.acc (49372%num) store)).
 - intro Match. exact(pair_49371_49571 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_49367_49569 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49569 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49367 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49569, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49367.
 destruct (is_zero(Store.acc (49370%num) store)).
 - intro Match. exact(pair_49369_49570 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_49365_49568 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49568 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49365 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49568, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49365.
 destruct (is_zero(Store.acc (49368%num) store)).
 - intro Match. exact(pair_49367_49569 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49363_49567 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49567 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49363 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49567, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49363.
 destruct (is_zero(Store.acc (49366%num) store)).
 - intro Match. exact(pair_49365_49568 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49361_49566 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49566 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49361 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49566, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49361.
 destruct (is_zero(Store.acc (49364%num) store)).
 - intro Match. exact(pair_49363_49567 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49359_49565 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49565 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49359 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49565, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49359.
 destruct (is_zero(Store.acc (49362%num) store)).
 - intro Match. exact(pair_49361_49566 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49357_49564 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49564 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49357 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49564, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49357.
 destruct (is_zero(Store.acc (49360%num) store)).
 - intro Match. exact(pair_49359_49565 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49355_49563 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49563 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49355 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49563, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49355.
 destruct (is_zero(Store.acc (49358%num) store)).
 - intro Match. exact(pair_49357_49564 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49353_49562 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49562 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49353 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49562, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49353.
 destruct (is_zero(Store.acc (49356%num) store)).
 - intro Match. exact(pair_49355_49563 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49351_49561 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49561 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49351 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49561, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49351.
 destruct (is_zero(Store.acc (49354%num) store)).
 - intro Match. exact(pair_49353_49562 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49349_49560 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49560 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49349 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49560, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49349.
 destruct (is_zero(Store.acc (49352%num) store)).
 - intro Match. exact(pair_49351_49561 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49347_49559 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49559 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49347 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49559, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49347.
 destruct (is_zero(Store.acc (49350%num) store)).
 - intro Match. exact(pair_49349_49560 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_49345_49558 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49558 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49345 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49558, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49345.
 destruct (is_zero(Store.acc (49348%num) store)).
 - intro Match. exact(pair_49347_49559 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_49343_49557 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49557 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49343 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49557, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49343.
 destruct (is_zero(Store.acc (49346%num) store)).
 - intro Match. exact(pair_49345_49558 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_49341_49556 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49556 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49341 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49556, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49341.
 destruct (is_zero(Store.acc (49344%num) store)).
 - intro Match. exact(pair_49343_49557 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_49339_49555 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49555 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49339 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49555, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49339.
 destruct (is_zero(Store.acc (49342%num) store)).
 - intro Match. exact(pair_49341_49556 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_49337_49554 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49554 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49337 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49554, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49337.
 destruct (is_zero(Store.acc (49340%num) store)).
 - intro Match. exact(pair_49339_49555 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_49335_49553 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49553 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49335 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49553, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49335.
 destruct (is_zero(Store.acc (49338%num) store)).
 - intro Match. exact(pair_49337_49554 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_49333_49552 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49552 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49333 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49552, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49333.
 destruct (is_zero(Store.acc (49336%num) store)).
 - intro Match. exact(pair_49335_49553 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_49331_49551 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49551 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49331 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49551, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49331.
 destruct (is_zero(Store.acc (49334%num) store)).
 - intro Match. exact(pair_49333_49552 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49329_49550 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49550 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49329 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49550, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49329.
 destruct (is_zero(Store.acc (49332%num) store)).
 - intro Match. exact(pair_49331_49551 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49327_49549 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49549 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49327 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49549, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49327.
 destruct (is_zero(Store.acc (49330%num) store)).
 - intro Match. exact(pair_49329_49550 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49325_49548 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49548 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49325 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49548, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49325.
 destruct (is_zero(Store.acc (49328%num) store)).
 - intro Match. exact(pair_49327_49549 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49323_49547 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49547 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49323 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49547, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49323.
 destruct (is_zero(Store.acc (49326%num) store)).
 - intro Match. exact(pair_49325_49548 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49321_49546 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49546 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49321 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49546, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49321.
 destruct (is_zero(Store.acc (49324%num) store)).
 - intro Match. exact(pair_49323_49547 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49319_49545 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49545 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49319 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49545, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49319.
 destruct (is_zero(Store.acc (49322%num) store)).
 - intro Match. exact(pair_49321_49546 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49317_49544 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49544 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49317 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49544, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49317.
 destruct (is_zero(Store.acc (49320%num) store)).
 - intro Match. exact(pair_49319_49545 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49315_49543 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49543 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49315 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49543, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49315.
 destruct (is_zero(Store.acc (49318%num) store)).
 - intro Match. exact(pair_49317_49544 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49313_49542 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49542 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49313 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49542, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49313.
 destruct (is_zero(Store.acc (49316%num) store)).
 - intro Match. exact(pair_49315_49543 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49311_49541 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49541 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49311 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49541, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49311.
 destruct (is_zero(Store.acc (49314%num) store)).
 - intro Match. exact(pair_49313_49542 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49309_49540 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49540 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49309 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49540, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49309.
 destruct (is_zero(Store.acc (49312%num) store)).
 - intro Match. exact(pair_49311_49541 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49307_49539 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49539 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49307 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49539, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49307.
 destruct (is_zero(Store.acc (49310%num) store)).
 - intro Match. exact(pair_49309_49540 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49305_49538 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49538 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49305 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49538, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49305.
 destruct (is_zero(Store.acc (49308%num) store)).
 - intro Match. exact(pair_49307_49539 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49303_49537 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49537 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49303 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49537, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49303.
 destruct (is_zero(Store.acc (49306%num) store)).
 - intro Match. exact(pair_49305_49538 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49301_49536 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49536 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49301 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49536, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49301.
 destruct (is_zero(Store.acc (49304%num) store)).
 - intro Match. exact(pair_49303_49537 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49299_49535 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49535 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49299 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49535, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49299.
 destruct (is_zero(Store.acc (49302%num) store)).
 - intro Match. exact(pair_49301_49536 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49297_49534 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49534 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49297 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49534, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49297.
 destruct (is_zero(Store.acc (49300%num) store)).
 - intro Match. exact(pair_49299_49535 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49295_49533 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49533 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49295 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49533, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49295.
 destruct (is_zero(Store.acc (49298%num) store)).
 - intro Match. exact(pair_49297_49534 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49293_49532 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49532 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49293 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49532, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49293.
 destruct (is_zero(Store.acc (49296%num) store)).
 - intro Match. exact(pair_49295_49533 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49291_49531 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49531 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49291 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49531, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49291.
 destruct (is_zero(Store.acc (49294%num) store)).
 - intro Match. exact(pair_49293_49532 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49289_49530 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49530 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49289 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49530, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49289.
 destruct (is_zero(Store.acc (49292%num) store)).
 - intro Match. exact(pair_49291_49531 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49287_49529 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49529 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49287 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49529, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49287.
 destruct (is_zero(Store.acc (49290%num) store)).
 - intro Match. exact(pair_49289_49530 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49285_49528 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49528 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49285 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49528, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49285.
 destruct (is_zero(Store.acc (49288%num) store)).
 - intro Match. exact(pair_49287_49529 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49283_49527 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49527 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49283 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49527, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49283.
 destruct (is_zero(Store.acc (49286%num) store)).
 - intro Match. exact(pair_49285_49528 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49281_49526 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49526 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49281 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49526, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49281.
 destruct (is_zero(Store.acc (49284%num) store)).
 - intro Match. exact(pair_49283_49527 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49279_49525 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49525 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49279 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49525, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49279.
 destruct (is_zero(Store.acc (49282%num) store)).
 - intro Match. exact(pair_49281_49526 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49277_49524 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49524 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49277 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49524, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49277.
 destruct (is_zero(Store.acc (49280%num) store)).
 - intro Match. exact(pair_49279_49525 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_49267_49270 store : atomic_disabled store -> DUTFUPriorityLane1.DUTFUPriorityLane1.value_49270 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49267 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_49270, DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_49267.
 destruct (is_zero(Store.acc (49278%num) store)).
 - intro Match. exact(pair_49277_49524 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma override_48607 store : nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_48567 store) 5=false -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_48607 store) 5=false.
Proof.
 intro Raw. unfold DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_48607. destruct (is_zero(Store.acc (48619%num) store)).
 - exact Raw.
 - reflexivity.
Qed.
Lemma override_48610 store : nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_48567 store) 5=false -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_48610 store) 5=false.
Proof.
 intro Raw. unfold DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_48610. destruct (is_zero(Store.acc (48615%num) store)).
 - exact(override_48607 store Raw).
 - reflexivity.
Qed.
Lemma override_48608 store : nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_48567 store) 5=false -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_48608 store) 5=false.
Proof.
 intro Raw. unfold DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_48608. destruct (is_zero(Store.acc (48611%num) store)).
 - exact(override_48610 store Raw).
 - reflexivity.
Qed.
Lemma override_48605 store : nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_48567 store) 5=false -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_48605 store) 5=false.
Proof.
 intro Raw. unfold DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_48605. destruct (is_zero(Store.acc (48609%num) store)).
 - exact(override_48607 store Raw).
 - exact(override_48608 store Raw).
Qed.
Lemma override_48522 store : nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_48567 store) 5=false -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_48522 store) 5=false.
Proof.
 intro Raw. unfold DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_48522. destruct (is_zero(Store.acc (48606%num) store)).
 - exact Raw.
 - exact(override_48605 store Raw).
Qed.
Theorem lsu_function_bit5 store : atomic_disabled store ->
 DUTFUPriorityLane1.DUTFUPriorityLane1.value_48523 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_48522 store) 5=false.
Proof.
 intros Disabled FU. apply override_48522.
 unfold DUTFUPriorityLane1.DUTFUPriorityLane1.value_48523 in FU.
 destruct (is_zero(Store.acc (49271%num) store)); last discriminate FU.
 unfold DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.value_48567. destruct (is_zero(Store.acc (49268%num) store)).
 - exact(pair_49267_49270 store Disabled FU).
 - reflexivity.
Qed.
Print Assumptions lsu_function_bit5.
End DUTFunctionFUDomainLane1.
