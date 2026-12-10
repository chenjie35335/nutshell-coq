From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require ActualFlatEdgeView ActualRegisterLane EXFunctionHistory EXWBCheckerTokenStep MDUResetCountdownHistory MDUDividerRequestGhost MDUDividerRequestValidity MDUDividerControlActual MDUDividerResetControl MDUDividerOutputSelection MDULaunchOwner MDULaunchNoFlush MDUMultiplierRecordedControl MDUPendingOwnerControlStep.
Module MDUDividerRequestOwner.
Definition owner_facts tokens store(req:MDUDividerRequestGhost.MDUDividerRequestGhost.request):Prop:=
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some(MDUDividerRequestGhost.MDUDividerRequestGhost.request_owner req) /\
 Store.acc 7967%num store=from_nat 3 2 /\Store.acc 8009%num store=[::true] /\
 Store.acc 44382%num store=[::true] /\Store.acc 44383%num store=[::true] /\Store.acc 8381%num store=[::false].
Theorem accepted_preserves choices k older i0 s0 i1 s1 tokens stores req
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 MDUDividerRequestGhost.MDUDividerRequestGhost.entry_matches choices k s0 tokens stores older i0 before(Some req) ->
 is_zero(Store.acc 44523%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=false ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 owner_facts(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)(ActualRegisterLane.ActualRegisterLane.lane_store after)req.
Proof.
 move=>History Eval Entry Active Reset.
 have Facts:=proj2 Entry. destruct Facts as[Cycle[Launch[Slot[At Tail]]]].
 have[Req[Div Rest]]:=MDUDividerOutputSelection.MDUDividerOutputSelection.accepted_fields choices k s0 tokens stores older i0 before History Active.
 have Request:is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=false by rewrite Req.
 have[FU LiveActive]:=MDULaunchOwner.MDULaunchOwner.active_input_live_fu before Request.
 have Live:=MDUMultiplierRecordedControl.MDUMultiplierRecordedControl.slot_live choices k s0 tokens stores older i0 _ before History Slot.
 have[_[Flush _]]:=MDULaunchNoFlush.MDULaunchNoFlush.active_request_no_flush before Request.
 have Pending:=MDUDividerOutputSelection.MDUDividerOutputSelection.accepted_output_selected choices k s0 tokens stores older i0 before History Active.
 exact(MDUPendingOwnerControlStep.MDUPendingOwnerControlStep.actual_step choices k older i0 s0 i1 s1 tokens stores _ true before after History Eval Slot FU Live Div Flush Reset Pending).
Qed.
Theorem waiting_preserves choices k older i0 s0 i1 s1 tokens stores req
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 owner_facts tokens(ActualRegisterLane.ActualRegisterLane.lane_store before)req ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 Store.acc 44420%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false] ->
 owner_facts(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)(ActualRegisterLane.ActualRegisterLane.lane_store after)req.
Proof.
 move=>History Eval[Slot[FU[Live[Div[Previous Flush]]]]] Reset Out.
 have Pending:Store.acc 41740%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false] by rewrite(MDUDividerOutputSelection.MDUDividerOutputSelection.two_true_output_selected before Div Previous)Out.
 exact(MDUPendingOwnerControlStep.MDUPendingOwnerControlStep.actual_step choices k older i0 s0 i1 s1 tokens stores _ true before after History Eval Slot FU Live Div Flush Reset Pending).
Qed.
Theorem history_owner choices k states tokens stores current:
 MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->
 forall previous inputs(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req,
 current=Some req ->owner_facts tokens(ActualRegisterLane.ActualRegisterLane.lane_store view)req.
Proof.
 move=>History. induction History as[ii initial k inputs states view Init Eval|k older i0 s0 i1 s1 tokens stores current entry v0 v1 Past IH Entry Eval];move=>previous nextinputs now req At.
 - discriminate At.
 - have Original:=MDUDividerRequestGhost.MDUDividerRequestGhost.projects choices k s0 tokens stores current Past.
   have[s[Bound[State Occupied]]]:=MDUDividerRequestValidity.MDUDividerRequestValidity.history_phase choices k s0 tokens stores current Past older i0 v0.
   have[valid[terminal[reset[V[T[R[Ready[Out[Next New]]]]]]]]]:=MDUDividerControlActual.MDUDividerControlActual.actual_control v0 s Bound State.
   have GlobalReset:Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=[::reset] by rewrite -(MDUDividerResetControl.MDUDividerResetControl.actual_reset v0)R.
   unfold MDUDividerRequestGhost.MDUDividerRequestGhost.advance in At. rewrite GlobalReset New Out in At.
   destruct reset;first discriminate At.
   have ResetOff:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=true by rewrite GlobalReset.
   rewrite -(MDUResetCountdownHistory.MDUResetCountdownHistory.same_store v1 now).
   destruct s as[|[|[|[|[|s]]]]];try discriminate Bound.
   + destruct valid.
     * change(entry=Some req)in At. rewrite At in Entry.
       have Active:is_zero(Store.acc 44523%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=false by rewrite New.
       exact(accepted_preserves choices k older i0 s0 i1 s1 tokens stores req v0 v1 Original Eval Entry Active ResetOff).
     * change(current=Some req)in At. rewrite At in Occupied. discriminate Occupied.
   + change(current=Some req)in At.
     exact(waiting_preserves choices k older i0 s0 i1 s1 tokens stores req v0 v1 Original Eval(IH older i0 v0 req At)ResetOff Out).
   + change(current=Some req)in At.
     exact(waiting_preserves choices k older i0 s0 i1 s1 tokens stores req v0 v1 Original Eval(IH older i0 v0 req At)ResetOff Out).
   + change(current=Some req)in At.
     exact(waiting_preserves choices k older i0 s0 i1 s1 tokens stores req v0 v1 Original Eval(IH older i0 v0 req At)ResetOff Out).
   + discriminate At.
Qed.
Print Assumptions accepted_preserves.
Print Assumptions waiting_preserves.
Print Assumptions history_owner.
End MDUDividerRequestOwner.
