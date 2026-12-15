From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoFormalExpr.
From NutProof Require MDUDividerReceiptComputeStep MDUDividerCounterHold MDUDividerResetControl.
Module MDUDividerReceiptInitializeStep.






(* Counter is the state2 component of the same-prefix induction. Survival is
   the actual Ghost advance equation, which internally excludes this edge's
   reset; neither is a new environment assumption. *)
Theorem initialize choices k older i0 s0 i1 s1 tokens stores current entry
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)req:
 MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k s0 tokens stores current ->current=Some req ->
 Store.acc 44509%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 2 ->
 MDUDividerRequestGhost.MDUDividerRequestGhost.advance(ActualRegisterLane.ActualRegisterLane.lane_store before)current entry=Some req ->
 (0<MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req)%Z ->to_Zpos(Store.acc 44497%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=MDUDividerReceiptSkip.MDUDividerReceiptSkip.skip req ->
 MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.invariant(MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.dividend req)(MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req)(MDUDividerReceiptSkip.MDUDividerReceiptSkip.skip req)
 (to_Zpos(Store.acc 44497%num(ActualRegisterLane.ActualRegisterLane.lane_store after)))
 (to_Zpos(Store.acc 44507%num(ActualRegisterLane.ActualRegisterLane.lane_store after)))0.
Proof.
 move=>Ghost Current State Survival Positive Counter.
 have History:=MDUDividerRequestGhost.MDUDividerRequestGhost.projects choices k s0 tokens stores current Ghost.
 have[valid[terminal[reset[Input[Term[Reset[Ready[Out[Next New]]]]]]]]]:=MDUDividerControlActual.MDUDividerControlActual.actual_control before 2 Logic.eq_refl State.
 have GlobalReset:Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::reset]by rewrite -(MDUDividerResetControl.MDUDividerResetControl.actual_reset before)Reset.
 unfold MDUDividerRequestGhost.MDUDividerRequestGhost.advance in Survival. rewrite GlobalReset New Out Current in Survival.
 destruct reset;first discriminate Survival.
 have CounterNext:=MDUDividerCounterHold.MDUDividerCounterHold.shift_transition choices k older i0 s0 i1 s1 tokens stores before after History State.
 rewrite Reset in CounterNext.
 have CounterValue:to_Zpos(Store.acc 44497%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=MDUDividerReceiptSkip.MDUDividerReceiptSkip.skip req by rewrite CounterNext Counter.
 have[BM AM]:=MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.history_magnitudes choices k s0 tokens stores current older i0 before req Ghost Current.
 have Shift:=MDUDividerActualTransitions.MDUDividerActualTransitions.shift_transition choices k older i0 s0 i1 s1 tokens stores before after History State.
 rewrite AM -to_Zpos_nat Counter in Shift.
 have Range:=MDUDividerReceiptSkip.MDUDividerReceiptSkip.skip_range choices k s0 tokens stores current older i0 before req Ghost Current.
 have High:=MDUDividerReceiptSkip.MDUDividerReceiptSkip.initial_high_bound choices k s0 tokens stores current older i0 before req Ghost Current Positive.
 have[Born At]:=MDUDividerRequestGhost.MDUDividerRequestGhost.history_sources choices k s0 tokens stores current Ghost req Current.
 have[ABound BBound]:=MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.born_bounds choices req Born.
 rewrite CounterValue Shift.
 exact(MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.initialize(MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.dividend req)(MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req)(MDUDividerReceiptSkip.MDUDividerReceiptSkip.skip req)ltac:(lia)Positive Range High).
Qed.
Print Assumptions initialize.
End MDUDividerReceiptInitializeStep.
