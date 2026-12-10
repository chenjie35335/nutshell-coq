From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MDUResetCountdownHistory MDUDividerRequestGhost MDUDividerInitialization MDUDividerStateRegister MDUDividerControlActual MDUDividerControlMath MDUDividerResetControl MDUMultiplierOutputSelection.
Module MDUDividerRequestValidity.
Local Opaque NutCoreModel.lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem history_phase choices k states tokens stores current:
 MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->
 forall previous inputs(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states),
 exists s,s<5 /\ Store.acc 44509%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 s /\
 MDUDividerRequestGhost.MDUDividerRequestGhost.occupied current=(s!=0).
Proof.
 move=>History. induction History as[ii initial k inputs states view Init Eval|k older i0 s0 i1 s1 tokens stores current entry v0 v1 Past IH Entry Eval];move=>previous nextinputs now.
 - exists 0. split;first reflexivity. split;last reflexivity.
   have Zero:=MDUDividerInitialization.MDUDividerInitialization.first_state_zero choices ii initial _ inputs states view Init.
   by rewrite -(MDUResetCountdownHistory.MDUResetCountdownHistory.same_store view now)Zero.
 - have[s[Bound[Word Occupied]]]:=IH older i0 v0.
   have[valid[terminal[reset[V[T[R[Ready[Out[Next New]]]]]]]]]:=MDUDividerControlActual.MDUDividerControlActual.actual_control v0 s Bound Word.
   have GlobalReset:Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=[::reset] by rewrite -(MDUDividerResetControl.MDUDividerResetControl.actual_reset v0)R.
   have EntryWord:=proj1 Entry. rewrite New MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.fit_bit in EntryWord.
   have FireBit:=f_equal(fun word:bits=>head false word)EntryWord. cbn in FireBit.
   exists(if reset then 0 else MDUDividerControlMath.MDUDividerControlMath.next_state s valid terminal). split.
   + destruct reset;first reflexivity. exact(MDUDividerControlMath.MDUDividerControlMath.next_bound s valid terminal Bound).
   + split.
     * rewrite -(MDUResetCountdownHistory.MDUResetCountdownHistory.same_store v1 now)
       (MDUDividerStateRegister.MDUDividerStateRegister.actual_current choices _ _ _ _ _ _ _ v0 v1)
       -(MDUDividerStateRegister.MDUDividerStateRegister.actual_next v0). exact Next.
     * unfold MDUDividerRequestGhost.MDUDividerRequestGhost.advance. rewrite GlobalReset New Out.
       destruct s as[|[|[|[|[|s]]]]];try discriminate Bound;destruct reset,valid,terminal;
       cbn[MDUDividerControlMath.MDUDividerControlMath.next_state MDUDividerRequestGhost.MDUDividerRequestGhost.occupied]in *;
       try rewrite Occupied;try rewrite -FireBit;reflexivity.
Qed.
Theorem actual_output_request choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 is_zero(Store.acc 44420%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists req,MDUDividerRequestGhost.MDUDividerRequestGhost.born choices req /\
 stores(MDUDividerRequestGhost.MDUDividerRequestGhost.request_owner req)=Some(MDUDividerRequestGhost.MDUDividerRequestGhost.issue req) /\
 Nat.lt(MDUDividerRequestGhost.MDUDividerRequestGhost.birth_cycle req)k.
Proof.
 move=>History Output. have[current Ghost]:=MDUDividerRequestGhost.MDUDividerRequestGhost.from_origin choices k states tokens stores History.
 have[s[Bound[Word Occupied]]]:=history_phase choices k states tokens stores current Ghost previous inputs view.
 have[valid[terminal[reset[V[T[R[Ready[Out Tail]]]]]]]]:=MDUDividerControlActual.MDUDividerControlActual.actual_control view s Bound Word.
 destruct current as[req|].
 - have[Born At]:=MDUDividerRequestGhost.MDUDividerRequestGhost.history_sources choices k states tokens stores(Some req)Ghost req Logic.eq_refl.
   exists req. exact(conj Born(conj At(MDUDividerRequestGhost.MDUDividerRequestGhost.history_age choices k states tokens stores(Some req)Ghost req Logic.eq_refl))).
 - rewrite Out in Output. destruct s as[|[|[|[|[|s]]]]];try discriminate Bound;try discriminate Output;discriminate Occupied.
Qed.
Print Assumptions history_phase.
Print Assumptions actual_output_request.
End MDUDividerRequestValidity.
