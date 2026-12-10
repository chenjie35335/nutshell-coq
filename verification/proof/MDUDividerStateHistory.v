From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ActualFlatEdgeView ActualRegisterLane EXFunctionHistory MDUResetCountdownHistory MDUDividerStateRegister MDUDividerInitialization MDUDividerControlActual MDUDividerControlMath.
Module MDUDividerStateHistory.
Theorem one_step_preserves {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)s:
 s<5 ->Store.acc 44509%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 s ->
 exists next,next<5 /\ Store.acc 44509%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 3 next.
Proof.
 move=>Bound Word. have[valid[terminal[reset[V[T[R[Ready[Out[Next New]]]]]]]]]:=MDUDividerControlActual.MDUDividerControlActual.actual_control view s Bound Word.
 exists(if reset then 0 else MDUDividerControlMath.MDUDividerControlMath.next_state s valid terminal). split;last exact Next.
 destruct reset;first reflexivity. exact(MDUDividerControlMath.MDUDividerControlMath.next_bound s valid terminal Bound).
Qed.
Theorem history_states choices k states tokens stores:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 forall previous inputs(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states),
 exists s,s<5 /\ Store.acc 44509%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 s /\
 exists next,next<5 /\ Store.acc 44509%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 3 next.
Proof.
 move=>History. induction History as[ii initial k inputs states view Init Eval|k older i0 s0 i1 s1 tokens stores v0 v1 Past IH Eval];move=>previous nextinputs current.
 - have Zero:=MDUDividerInitialization.MDUDividerInitialization.first_state_zero choices ii initial _ inputs states view Init.
   have Word:Store.acc 44509%num(ActualRegisterLane.ActualRegisterLane.lane_store current)=from_nat 3 0 by rewrite -(MDUResetCountdownHistory.MDUResetCountdownHistory.same_store view current)Zero.
   exists 0. split;first reflexivity. split;first exact Word. exact(one_step_preserves current 0 Logic.eq_refl Word).
 - have[s[Bound[Word[next[NextBound NextWord]]]]]:=IH older i0 v0.
   have AfterWord:Store.acc 44509%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=from_nat 3 next.
   { by rewrite(MDUDividerStateRegister.MDUDividerStateRegister.actual_current choices _ _ _ _ _ _ _ v0 v1)-(MDUDividerStateRegister.MDUDividerStateRegister.actual_next v0)NextWord. }
   have CurrentWord:Store.acc 44509%num(ActualRegisterLane.ActualRegisterLane.lane_store current)=from_nat 3 next by rewrite -(MDUResetCountdownHistory.MDUResetCountdownHistory.same_store v1 current)AfterWord.
   exists next. split;first exact NextBound. split;first exact CurrentWord. exact(one_step_preserves current next NextBound CurrentWord).
Qed.
Theorem output_active_finish choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 is_zero(Store.acc 44420%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 44509%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 4.
Proof.
 move=>History Active. have[s[Bound[Word Next]]]:=history_states choices k states tokens stores History previous inputs view.
 have[valid[terminal[reset[V[T[R[Ready[Out Rest]]]]]]]]:=MDUDividerControlActual.MDUDividerControlActual.actual_control view s Bound Word.
 rewrite Out in Active. destruct s as[|[|[|[|[|s]]]]];try discriminate Active;try discriminate Bound. exact Word.
Qed.
Theorem ready_active_idle choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 is_zero(Store.acc 44423%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 44509%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0.
Proof.
 move=>History Active. have[s[Bound[Word Next]]]:=history_states choices k states tokens stores History previous inputs view.
 have[valid[terminal[reset[V[T[R[Ready[Out Rest]]]]]]]]:=MDUDividerControlActual.MDUDividerControlActual.actual_control view s Bound Word.
 rewrite Ready in Active. destruct s as[|[|[|[|[|s]]]]];try discriminate Active;try discriminate Bound. exact Word.
Qed.
Theorem finish_next_idle choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 is_zero(Store.acc 44420%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 44509%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 3.
Proof.
 move=>History Active. have Word:=output_active_finish choices k states tokens stores previous inputs view History Active.
 have[valid[terminal[reset[V[T[R[Ready[Out[Next New]]]]]]]]]:=MDUDividerControlActual.MDUDividerControlActual.actual_control view 4 Logic.eq_refl Word.
 destruct reset,valid,terminal;exact Next.
Qed.
Theorem new_request_idle choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 is_zero(Store.acc 44523%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 44509%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0.
Proof.
 move=>History Active. have[s[Bound[Word Tail]]]:=history_states choices k states tokens stores History previous inputs view.
 have[valid[terminal[reset[V[T[R[Ready[Out[Next New]]]]]]]]]:=MDUDividerControlActual.MDUDividerControlActual.actual_control view s Bound Word.
 rewrite New in Active. destruct s as[|[|[|[|[|s]]]]];try discriminate Active;try discriminate Bound. exact Word.
Qed.
Print Assumptions history_states.
Print Assumptions output_active_finish.
Print Assumptions ready_active_idle.
Print Assumptions finish_next_idle.
Print Assumptions new_request_idle.
End MDUDividerStateHistory.
