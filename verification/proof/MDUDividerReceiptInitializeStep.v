From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoFormalExpr.
From NutProof Require MDUDividerReceiptComputeStep MDUDividerCounterHold MDUDividerResetControl.
Module MDUDividerReceiptInitializeStep.
Module G:=MDUDividerRequestGhost.MDUDividerRequestGhost.
Module A:=MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.
Module S:=MDUDividerReceiptSkip.MDUDividerReceiptSkip.
Module I:=MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
(* Counter is the state2 component of the same-prefix induction. Survival is
   the actual Ghost advance equation, which internally excludes this edge's
   reset; neither is a new environment assumption. *)
Theorem initialize choices k older i0 s0 i1 s1 tokens stores current entry
 (before:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)req:
 G.history choices k s0 tokens stores current ->current=Some req ->
 Store.acc 44509%num(L.lane_store before)=from_nat 3 2 ->
 G.advance(L.lane_store before)current entry=Some req ->
 (0<A.divisor req)%Z ->to_Zpos(Store.acc 44497%num(L.lane_store before))=S.skip req ->
 I.invariant(A.dividend req)(A.divisor req)(S.skip req)
 (to_Zpos(Store.acc 44497%num(L.lane_store after)))
 (to_Zpos(Store.acc 44507%num(L.lane_store after)))0.
Proof.
 move=>Ghost Current State Survival Positive Counter.
 have History:=G.projects choices k s0 tokens stores current Ghost.
 have[valid[terminal[reset[Input[Term[Reset[Ready[Out[Next New]]]]]]]]]:=MDUDividerControlActual.MDUDividerControlActual.actual_control before 2 Logic.eq_refl State.
 have GlobalReset:Store.acc 1297%num(L.lane_store before)=[::reset]by rewrite -(MDUDividerResetControl.MDUDividerResetControl.actual_reset before)Reset.
 unfold G.advance in Survival. rewrite GlobalReset New Out Current in Survival.
 destruct reset;first discriminate Survival.
 have CounterNext:=MDUDividerCounterHold.MDUDividerCounterHold.shift_transition choices k older i0 s0 i1 s1 tokens stores before after History State.
 rewrite Reset in CounterNext.
 have CounterValue:to_Zpos(Store.acc 44497%num(L.lane_store after))=S.skip req by rewrite CounterNext Counter.
 have[BM AM]:=A.history_magnitudes choices k s0 tokens stores current older i0 before req Ghost Current.
 have Shift:=MDUDividerActualTransitions.MDUDividerActualTransitions.shift_transition choices k older i0 s0 i1 s1 tokens stores before after History State.
 rewrite AM -to_Zpos_nat Counter in Shift.
 have Range:=S.skip_range choices k s0 tokens stores current older i0 before req Ghost Current.
 have High:=S.initial_high_bound choices k s0 tokens stores current older i0 before req Ghost Current Positive.
 have[Born At]:=G.history_sources choices k s0 tokens stores current Ghost req Current.
 have[ABound BBound]:=A.born_bounds choices req Born.
 rewrite CounterValue Shift.
 exact(I.initialize(A.dividend req)(A.divisor req)(S.skip req)ltac:(lia)Positive Range High).
Qed.
Print Assumptions initialize.
End MDUDividerReceiptInitializeStep.
