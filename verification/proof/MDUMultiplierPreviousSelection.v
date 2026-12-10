From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ActualFlatEdgeView ActualRegisterLane EXFunctionHistory EXIssueHistoryPrefix EXWBCheckerTokenStep MDUMultiplierRequestGhost MDUMultiplierRequestValidity MDUMultiplierRecordedControl MDUMultiplierIsDivRegister MDUResetCountdownHistory.
Module MDUMultiplierPreviousSelection.
Lemma member_owner_before_previous choices k states tokens stores pipe req:
 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.history choices k states tokens stores pipe ->
 List.In(Some req)(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.entries pipe) ->
 Nat.lt(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.request_owner req)k.-1.
Proof.
 move=>History Member.
 have[Born At]:=MDUMultiplierRequestValidity.MDUMultiplierRequestValidity.history_sources choices k states tokens stores pipe History req Member.
 destruct Born as[birth[launch_states[launch_tokens[launch_stores[previous[inputs[view[LaunchHistory Facts]]]]]]]].
 destruct Facts as[Cycle[Launch[Slot[LaunchAt Rest]]]].
 have Bound:=EXIssueHistoryPrefix.EXIssueHistoryPrefix.recorded_before choices birth launch_states launch_tokens launch_stores LaunchHistory _ _ LaunchAt.
 have[A0[A1[A2 A3]]]:=MDUMultiplierRequestValidity.MDUMultiplierRequestValidity.history_ages choices k states tokens stores pipe History.
 cbn[MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.entries List.In]in Member.
 destruct Member as[S0|[S1|[S2|[S3|Bad]]]].
 - rewrite(A0 req S0)Cycle. cbn. exact Bound.
 - rewrite(A1 req S1)Cycle. cbn. lia.
 - rewrite(A2 req S2)Cycle. cbn. lia.
 - rewrite(A3 req S3)Cycle. cbn. lia.
 - contradiction.
Qed.
Theorem recorded_previous_selector_false choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.born choices req ->
 stores(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.request_owner req)=Some(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.issue req) ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.request_owner req) ->
 Nat.lt(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.request_owner req)k.-1 ->
 Store.acc 44383%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>History Born At Slot Bound.
 destruct History as[ii initial n sample states first Init First|n older i0 s0 i1 s1 old_tokens old_stores v0 v1 Past Eval];first discriminate Slot.
 cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token]in Slot.
 case R:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)))in Slot;last discriminate Slot.
 case F:(is_zero(Store.acc 8381%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)))in Slot;last discriminate Slot.
 case I:(is_zero(Store.acc 8324%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)))in Slot.
 - case C:(is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)))in Slot;last discriminate Slot.
   rewrite /EXFunctionHistory.EXFunctionHistory.record_issue I in At.
   have[_[_ PreviousDiv]]:=MDUMultiplierRecordedControl.MDUMultiplierRecordedControl.recorded_control choices n s0 old_tokens old_stores older i0 v0 req Past Born At Slot.
   by rewrite -(MDUResetCountdownHistory.MDUResetCountdownHistory.same_store v1 view)(MDUMultiplierIsDivRegister.MDUMultiplierIsDivRegister.actual_current choices _ _ _ _ _ _ _ v0 v1)PreviousDiv.
 - have Equal:=Some_inj Slot. change(Nat.lt(MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.request_owner req)n)in Bound.
   rewrite Equal in Bound. exfalso. exact(Nat.lt_irrefl _ Bound).
Qed.
Print Assumptions member_owner_before_previous.
Print Assumptions recorded_previous_selector_false.
End MDUMultiplierPreviousSelection.
