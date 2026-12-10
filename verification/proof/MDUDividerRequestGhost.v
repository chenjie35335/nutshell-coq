From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane EXFunctionHistory EXWBCheckerTokenStep EXWBCheckerTokenHistory EXIssueHistoryPrefix MDUInputPorts MDULaunchOwner MDUDividerStateHistory MDUDividerControlActual MDUDividerOutputSelection.
Module MDUDividerRequestGhost.
Record request:=Request{birth_cycle:nat;request_owner:nat;issue:Store.t;launch:Store.t;ex1:bool;wb1:bool;ex2:bool;wb2:bool}.
Definition occupied(entry:option request):bool:=match entry with Some _=>true|None=>false end.
Definition birth_facts choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:Prop:=
 birth_cycle req=k /\ launch req=ActualRegisterLane.ActualRegisterLane.lane_store view /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some(request_owner req) /\stores(request_owner req)=Some(issue req) /\
 DUTRFForwardedOperands.DUTRFForwardedOperands.forwarding_bits(issue req)(ex1 req)(wb1 req)(ex2 req)(wb2 req) /\
 is_zero(Store.acc 44523%num(launch req))=false /\
 Store.acc 41549%num(launch req)=LoCircuit.LoCircuit.fit(Fuint 64)(DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand false(ex1 req)(wb1 req)(issue req)) /\
 Store.acc 41548%num(launch req)=LoCircuit.LoCircuit.fit(Fuint 64)(DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand true(ex2 req)(wb2 req)(issue req)).
Definition born choices req:Prop:=exists k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states),
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores /\birth_facts choices k states tokens stores previous inputs view req.
Definition entry_matches choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)entry:Prop:=
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 44523%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::occupied entry] /\
 match entry with Some req=>birth_facts choices k states tokens stores previous inputs view req|None=>True end.
Definition advance(store:Store.t)(current entry:option request):option request:=
 if is_zero(Store.acc 1297%num store)then
 if is_zero(Store.acc 44523%num store)then
 if is_zero(Store.acc 44420%num store)then current else None
 else entry else None.
Theorem entry_exists choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->exists entry,entry_matches choices k states tokens stores previous inputs view entry.
Proof.
 move=>History. have[s[Bound[State Tail]]]:=MDUDividerStateHistory.MDUDividerStateHistory.history_states choices k states tokens stores History previous inputs view.
 have[valid[terminal[reset[V[T[R[Ready[Out[Next New]]]]]]]]]:=MDUDividerControlActual.MDUDividerControlActual.actual_control view s Bound State.
 destruct((s==0)&&valid)eqn:Fire.
 - have Accepted:is_zero(Store.acc 44523%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite New.
   have[Req[Div Rest]]:=MDUDividerOutputSelection.MDUDividerOutputSelection.accepted_fields choices k states tokens stores previous inputs view History Accepted.
   have RequestActive:is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Req.
   have[owner[Slot FU]]:=MDULaunchOwner.MDULaunchOwner.actual_request_owner choices k states tokens stores previous inputs view History RequestActive.
   have[issue_store[el[wl[er[wr[At[Flags[Left Right]]]]]]]]:=MDUInputPorts.MDUInputPorts.same_owner_operands choices k states tokens stores History previous inputs view owner Slot.
   exists(Some(Request k owner issue_store(ActualRegisterLane.ActualRegisterLane.lane_store view)el wl er wr)). split.
   + by rewrite New.
   + unfold birth_facts;cbn. exact(conj erefl(conj erefl(conj Slot(conj At(conj Flags(conj Accepted(conj Left Right))))))).
 - exists None. split;last exact I. by rewrite New.
Qed.
Inductive history(choices:LoFormalExpr.LoFormalExpr.invalid_choices):nat->LoCircuit.LoCircuit.circuit_state->EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens->(nat->option Store.t)->option request->Prop:=
 |first:forall ii initial k inputs states(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)initial inputs states),
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]ii true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]initial inputs false=Some states ->
 history choices k states EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None
 |next:forall k older i0 s0 i1 s1 tokens stores current entry
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1),
 history choices k s0 tokens stores current ->
 entry_matches choices k s0 tokens stores older i0 v0 entry ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 history choices k.+1 s1(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)
 (EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store v0)stores)(advance(ActualRegisterLane.ActualRegisterLane.lane_store v0)current entry).
Theorem projects choices k states tokens stores current:
 history choices k states tokens stores current ->EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores.
Proof.
 move=>H. induction H as[ii initial k inputs states view Init Eval|k older i0 s0 i1 s1 tokens stores current entry v0 v1 Past IH Entry Eval].
 - exact(EXFunctionHistory.EXFunctionHistory.origin_first choices ii initial k inputs states view Init Eval).
 - exact(EXFunctionHistory.EXFunctionHistory.origin_next choices k older i0 s0 i1 s1 tokens stores v0 v1 IH Eval).
Qed.
Theorem from_origin choices k states tokens stores:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->exists current,history choices k states tokens stores current.
Proof.
 move=>H. induction H as[ii initial k inputs states view Init Eval|k older i0 s0 i1 s1 tokens stores v0 v1 Past IH Eval].
 - exists None. exact(first choices ii initial k inputs states view Init Eval).
 - destruct IH as[current Ghost]. have[entry Entry]:=entry_exists choices k s0 tokens stores older i0 v0 Past.
   exists(advance(ActualRegisterLane.ActualRegisterLane.lane_store v0)current entry).
   exact(next choices k older i0 s0 i1 s1 tokens stores current entry v0 v1 Ghost Entry Eval).
Qed.
Theorem history_sources choices k states tokens stores current:
 history choices k states tokens stores current ->forall req,current=Some req ->born choices req /\stores(request_owner req)=Some(issue req).
Proof.
 move=>H. induction H as[ii initial k inputs states view Init Eval|k older i0 s0 i1 s1 tokens stores current entry v0 v1 Past IH Entry Eval];move=>req At.
 - discriminate At.
 - have Original:=projects choices k s0 tokens stores current Past.
   unfold advance in At. case R:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)))in At;last discriminate At.
   case N:(is_zero(Store.acc 44523%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)))in At.
   + case O:(is_zero(Store.acc 44420%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)))in At;last discriminate At.
     have[Born Saved]:=IH req At. split;first exact Born.
     have Bound:=EXIssueHistoryPrefix.EXIssueHistoryPrefix.recorded_before choices k s0 tokens stores Original _ _ Saved.
     rewrite(EXIssueHistoryPrefix.EXIssueHistoryPrefix.record_old k(ActualRegisterLane.ActualRegisterLane.lane_store v0)stores(request_owner req)Bound). exact Saved.
   + rewrite At in Entry. have Birth:=proj2 Entry. have SavedBirth:=Birth.
     destruct Birth as[Cycle[Launch[Slot[Saved Rest]]]]. split.
     * exists k,s0,tokens,stores,older,i0,v0. exact(conj Original SavedBirth).
     * have Bound:=EXIssueHistoryPrefix.EXIssueHistoryPrefix.recorded_before choices k s0 tokens stores Original _ _ Saved.
       rewrite(EXIssueHistoryPrefix.EXIssueHistoryPrefix.record_old k(ActualRegisterLane.ActualRegisterLane.lane_store v0)stores(request_owner req)Bound). exact Saved.
Qed.
Theorem history_age choices k states tokens stores current:
 history choices k states tokens stores current ->forall req,current=Some req ->Nat.lt(birth_cycle req)k.
Proof.
 move=>H. induction H as[ii initial k inputs states view Init Eval|k older i0 s0 i1 s1 tokens stores current entry v0 v1 Past IH Entry Eval];move=>req At.
 - discriminate At.
 - unfold advance in At. case R:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)))in At;last discriminate At.
   case N:(is_zero(Store.acc 44523%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)))in At.
   + case O:(is_zero(Store.acc 44420%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)))in At;last discriminate At.
     exact(Nat.lt_trans _ _ _(IH req At)(Nat.lt_succ_diag_r k)).
   + rewrite At in Entry. have Cycle:=proj1(proj2 Entry). rewrite Cycle. exact(Nat.lt_succ_diag_r k).
Qed.
Print Assumptions history_sources.
Print Assumptions history_age.
Print Assumptions entry_exists.
Print Assumptions from_origin.
End MDUDividerRequestGhost.
