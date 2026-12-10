From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ActualFlatEdgeView ActualRegisterLane EXFunctionHistory MDUResetCountdownHistory MDUDividerCounterInitialization MDUDividerCounterRegister.
Module MDUDividerCounterWidth.
Theorem history_width choices k states tokens stores:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 forall previous inputs(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states),
 size(Store.acc 44497%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 6.
Proof.
 move=>History. induction History as[ii initial k inputs states view Init Eval|k older i0 s0 i1 s1 tokens stores v0 v1 Past IH Eval];move=>previous nextinputs current.
 - rewrite -(MDUResetCountdownHistory.MDUResetCountdownHistory.same_store view current)
   (MDUDividerCounterInitialization.MDUDividerCounterInitialization.first_counter_zero choices ii initial _ inputs states view Init)size_zeros. reflexivity.
 - rewrite -(MDUResetCountdownHistory.MDUResetCountdownHistory.same_store v1 current).
   exact(MDUDividerCounterRegister.MDUDividerCounterRegister.actual_current_width choices _ _ _ _ _ _ _ v0 v1).
Qed.
Theorem count_bound choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 to_nat(Store.acc 44497%num(ActualRegisterLane.ActualRegisterLane.lane_store view))<64.
Proof.
 move=>History. have Bound:=to_nat_bounded(Store.acc 44497%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 by rewrite(history_width choices k states tokens stores History previous inputs view)in Bound.
Qed.
Print Assumptions history_width.
Print Assumptions count_bound.
End MDUDividerCounterWidth.
