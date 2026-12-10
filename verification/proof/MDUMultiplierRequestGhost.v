From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane EXFunctionHistory EXIssueHistoryPrefix MDUMultiplierFirstCycle MDUMultiplierOutputOrigin MDUMultiplierOutputOriginBindings MDULaunchOwner MDUInputPorts MDURequestControl MDUMultiplierRegister44893 MDUMultiplierRegister44892 MDUMultiplierRegister44890 MDUMultiplierRegister44891 ParameterizedRFTransitionCone LoExpressionFacts EffectiveWriteIntent.
Module MDUMultiplierRequestGhost.
Record request := Request {
 birth_cycle:nat; request_owner:nat; issue:Store.t; launch:Store.t;
 ex1:bool; wb1:bool; ex2:bool; wb2:bool
}.
Definition occupied (entry:option request):bool:=match entry with Some _=>true|None=>false end.
Record pipeline := Pipeline {stage0:option request;stage1:option request;stage2:option request;stage3:option request}.
Definition empty:=Pipeline None None None None.
Definition advance pipe entry:=Pipeline entry(stage0 pipe)(stage1 pipe)(stage2 pipe).
Definition entries pipe:seq(option request):=[::stage0 pipe;stage1 pipe;stage2 pipe;stage3 pipe].
Definition birth_facts choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states) req:Prop:=
 birth_cycle req=k /\ launch req=ActualRegisterLane.ActualRegisterLane.lane_store view /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some(request_owner req) /\ stores(request_owner req)=Some(issue req) /\
 DUTRFForwardedOperands.DUTRFForwardedOperands.forwarding_bits(issue req)(ex1 req)(wb1 req)(ex2 req)(wb2 req) /\
 is_zero(Store.acc 44894%num(launch req))=false /\
 Store.acc 41549%num(launch req)=LoCircuit.LoCircuit.fit(Fuint 64)(DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand false(ex1 req)(wb1 req)(issue req)) /\
 Store.acc 41548%num(launch req)=LoCircuit.LoCircuit.fit(Fuint 64)(DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand true(ex2 req)(wb2 req)(issue req)).
Definition born choices req:Prop:=exists k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states),
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores /\ birth_facts choices k states tokens stores previous inputs view req.
Definition entry_matches choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states) entry:Prop:=
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 44894%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::occupied entry] /\
 match entry with Some req=>birth_facts choices k states tokens stores previous inputs view req|None=>True end.
Lemma fit_bit bit:LoCircuit.LoCircuit.fit(Fuint 1)[::bit]=[::bit].
Proof. by destruct bit. Qed.
Lemma fire_bit {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 exists bit,Store.acc 44894%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::bit].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 44894%num _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44894%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 44422%num)(@Eref VarOrder.T 44402%num))
 ltac:(apply MDUMultiplierOutputOriginBindings.MDUMultiplierOutputOriginBindings.pending;cbn[MDUMultiplierOutputOriginBindings.MDUMultiplierOutputOriginBindings.statements List.In];tauto))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(MDUMultiplierOutputOrigin.MDUMultiplierOutputOrigin.field_type view 44422%num(Fuint 1)ltac:(cbn[MDUMultiplierOutputOrigin.MDUMultiplierOutputOrigin.fields List.In];tauto))
 (MDUMultiplierOutputOrigin.MDUMultiplierOutputOrigin.field_type view 44402%num(Fuint 1)ltac:(cbn[MDUMultiplierOutputOrigin.MDUMultiplierOutputOrigin.fields List.In];tauto))in Value.
 have Width:size(Store.acc 44894%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1.
 { by rewrite Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 exact(EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ Width).
Qed.
Theorem entry_exists choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 exists entry,entry_matches choices k states tokens stores previous inputs view entry.
Proof.
 move=>History. have[bit Word]:=fire_bit view. destruct bit.
 - have Accepted:is_zero(Store.acc 44894%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Word.
   have[owner[Slot FU]]:=MDULaunchOwner.MDULaunchOwner.actual_request_owner choices k states tokens stores previous inputs view History(MDUMultiplierOutputOrigin.MDUMultiplierOutputOrigin.accepted_input_active view Accepted).
   have[issue_store[el[wl[er[wr[At[Flags[Left Right]]]]]]]]:=MDUInputPorts.MDUInputPorts.same_owner_operands choices k states tokens stores History previous inputs view owner Slot.
   exists(Some(Request k owner issue_store(ActualRegisterLane.ActualRegisterLane.lane_store view)el wl er wr)). split.
   + by rewrite Word.
   + unfold birth_facts;cbn. exact(conj erefl(conj erefl(conj Slot(conj At(conj Flags(conj Accepted(conj Left Right))))))).
 - exists None. split;last exact I. by rewrite Word.
Qed.
Inductive history (choices:LoFormalExpr.LoFormalExpr.invalid_choices):nat->LoCircuit.LoCircuit.circuit_state->EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens->(nat->option Store.t)->pipeline->Prop:=
| first:forall initial_inputs initial k inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)initial inputs states),
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]initial inputs false=Some states ->
 history choices k states EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)empty
| next:forall k older i0 s0 i1 s1 tokens stores pipe entry
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1),
 history choices k s0 tokens stores pipe ->
 entry_matches choices k s0 tokens stores older i0 v0 entry ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 history choices k.+1 s1
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)
 (EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store v0)stores)(advance pipe entry).
Theorem projects choices k states tokens stores pipe:
 history choices k states tokens stores pipe ->EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores.
Proof.
 move=>History. induction History as[ii initial k inputs states view Init Eval|k older i0 s0 i1 s1 tokens stores pipe entry v0 v1 Past IH Entry Eval].
 - exact(EXFunctionHistory.EXFunctionHistory.origin_first choices ii initial k inputs states view Init Eval).
 - exact(EXFunctionHistory.EXFunctionHistory.origin_next choices k older i0 s0 i1 s1 tokens stores v0 v1 IH Eval).
Qed.
Theorem from_origin choices k states tokens stores:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->exists pipe,history choices k states tokens stores pipe.
Proof.
 move=>History. induction History as[ii initial k inputs states view Init Eval|k older i0 s0 i1 s1 tokens stores v0 v1 Past IH Eval].
 - exists empty. exact(first choices ii initial k inputs states view Init Eval).
 - destruct IH as[pipe Ghost]. have[entry Entry]:=entry_exists choices k s0 tokens stores older i0 v0 Past.
   exists(advance pipe entry). exact(next choices k older i0 s0 i1 s1 tokens stores pipe entry v0 v1 Ghost Entry Eval).
Qed.
Print Assumptions entry_exists.
Print Assumptions from_origin.
End MDUMultiplierRequestGhost.
