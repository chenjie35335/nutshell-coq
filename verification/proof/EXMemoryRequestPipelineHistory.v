From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryCacheCreditHistory DUTMemoryRequestPipelineTransition DUTMemoryRequestPipelineFrame DUTMemoryRequestPipelineControl.
Module EXMemoryRequestPipelineHistory.
Definition advance_query k(state:LoCircuit.LoCircuit.module_state)tokens credit :=
 if is_zero(Store.acc 3566%num(LoCircuit.LoCircuit.next_registers state))then None else
 if is_zero(Store.acc 3729%num(LoCircuit.LoCircuit.current_values state))then credit else
 Some(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.Capture k(LoCircuit.LoCircuit.current_values state)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens)).
(* A same-cycle output transfer carries the OLD query credit. *)
Definition advance_output(state:LoCircuit.LoCircuit.module_state)(query output:option EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture) :=
 if is_zero(Store.acc 3554%num(LoCircuit.LoCircuit.next_registers state))then None else
 if is_zero(Store.acc 3724%num(LoCircuit.LoCircuit.current_values state))then output else query.
Inductive history(q:MemoryQueueControlEdge.MemoryQueueControlEdge.queue)(choices:LoFormalExpr.LoFormalExpr.invalid_choices):
 nat->LoCircuit.LoCircuit.circuit_state->EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens->(nat->option Store.t)->
 option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture->seq(option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture)->
 option EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture->
 option EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture->option EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture->Prop :=
| history_first :forall initial_inputs initial k inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)initial inputs states),
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::]initial_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1 [::lo_module_0] 0%num [::]initial inputs false=Some states ->
 history q choices k states EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None [::]None None None
| history_next :forall k older i0 s0 i1 s1 tokens stores entry labels cache query output
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1),
 history q choices k s0 tokens stores entry labels cache query output ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1 [::lo_module_0] 0%num [::]s0 i1 false=Some s1 ->
 history q choices k.+1 s1(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)
 (EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store v0)stores)
 (EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)
 (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))(EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)labels)
 (EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens cache)
 (advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens query)
 (advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)query output).
Theorem projects_same_cache q choices k states tokens stores entry labels cache query output :
 history q choices k states tokens stores entry labels cache query output ->
 EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.history q choices k states tokens stores entry labels cache.
Proof.
 move=> History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 History IH Evaluate].
 - exact(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.history_first q choices initial_inputs initial k inputs states view Initialize Evaluate).
 - exact(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.history_next q choices k older i0 s0 i1 s1 tokens stores entry labels cache v0 v1 IH Evaluate).
Qed.
Theorem same_cache_has_pipeline q choices k states tokens stores entry labels cache :
 EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.history q choices k states tokens stores entry labels cache ->
 exists query output,history q choices k states tokens stores entry labels cache query output.
Proof.
 move=> History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores entry labels cache v0 v1 History IH Evaluate].
 - exists None,None. exact(history_first q choices initial_inputs initial k inputs states view Initialize Evaluate).
 - destruct IH as[query[output Previous]]. eexists. eexists.
   exact(history_next q choices k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Previous Evaluate).
Qed.
Print Assumptions projects_same_cache.
Print Assumptions same_cache_has_pipeline.

Lemma zero_one word :size word= 1 ->is_zero word=true ->word=[::false].
Proof.
 move=> Size Zero. destruct word as[|b rest];first discriminate Size. destruct rest;last discriminate Size.
 destruct b;first discriminate Zero. reflexivity.
Qed.
Lemma query_busy_hold {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 size(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 ->is_zero(Store.acc 3566%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false ->
 is_zero(Store.acc 3729%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=> Width Busy NotSet. case Old:(is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 have Word:=zero_one _ Width Old.
 have Next:=DUTMemoryRequestPipelineTransition.DUTMemoryRequestPipelineTransition.query_next_state view Width.
 unfold DUTMemoryRequestPipelineTransitionView.DUTMemoryRequestPipelineTransitionView.value_3565,DUTMemoryRequestPipelineTransitionView.DUTMemoryRequestPipelineTransitionView.value_3727,DUTMemoryRequestPipelineTransitionView.DUTMemoryRequestPipelineTransitionView.value_3728,DUTMemoryRequestPipelineTransitionView.DUTMemoryRequestPipelineTransitionView.value_3566 in Next.
 rewrite NotSet Word in Next.
 case Reset:(is_zero(Store.acc 107%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next;
 case Flush:(is_zero(Store.acc 76%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next;
 case Clear:(is_zero(Store.acc 3731%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next;rewrite Next in Busy;discriminate Busy.
Qed.
Lemma output_busy_hold {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 size(Store.acc 3554%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 ->is_zero(Store.acc 3554%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false ->
 is_zero(Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->is_zero(Store.acc 3554%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=> Width Busy NotSet. case Old:(is_zero(Store.acc 3554%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 have Word:=zero_one _ Width Old.
 have Next:=DUTMemoryRequestPipelineTransition.DUTMemoryRequestPipelineTransition.output_next_state view Width.
 unfold DUTMemoryRequestPipelineTransitionView.DUTMemoryRequestPipelineTransitionView.value_3553,DUTMemoryRequestPipelineTransitionView.DUTMemoryRequestPipelineTransitionView.value_3722,DUTMemoryRequestPipelineTransitionView.DUTMemoryRequestPipelineTransitionView.value_3723,DUTMemoryRequestPipelineTransitionView.DUTMemoryRequestPipelineTransitionView.value_3554 in Next.
 rewrite NotSet Word in Next.
 case Reset:(is_zero(Store.acc 107%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next;
 case Flush:(is_zero(Store.acc 76%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next;
 case Clear:(is_zero(Store.acc 3725%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next;rewrite Next in Busy;discriminate Busy.
Qed.
Theorem current_credits q choices k states tokens stores entry labels cache query output :
 history q choices k states tokens stores entry labels cache query output ->
 exists state,LoCircuit.LoCircuit.state_at [::]states=Some state /\
 size(Store.acc 3566%num(LoCircuit.LoCircuit.current_values state))= 1 /\
 size(Store.acc 3554%num(LoCircuit.LoCircuit.current_values state))= 1 /\
 EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.valid_credit(Store.acc 3566%num(LoCircuit.LoCircuit.current_values state))query /\
 EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.valid_credit(Store.acc 3554%num(LoCircuit.LoCircuit.current_values state))output.
Proof.
 move=> History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 History IH Evaluate].
 - exists(ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split;first exact(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
   have QZero:=DUTMemoryRequestPipelineFrame.DUTMemoryRequestPipelineFrame.first_edge_idle choices initial_inputs initial(LoFormalExpr.LoFormalExpr.Cycle k)inputs states view DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.Query Initialize.
   have OZero:=DUTMemoryRequestPipelineFrame.DUTMemoryRequestPipelineFrame.first_edge_idle choices initial_inputs initial(LoFormalExpr.LoFormalExpr.Cycle k)inputs states view DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.Output Initialize.
   cbn[DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.reg]in QZero,OZero.
   rewrite QZero OZero. repeat split;reflexivity.
 - destruct IH as[state[Root[QWidth[OWidth[QOwned OOwned]]]]].
   have Same:=ActualFlatEdgeView.ActualFlatEdgeView.view_root v0. rewrite Root in Same. inversion Same;subst state.
   have QCarry:=DUTMemoryRequestPipelineFrame.DUTMemoryRequestPipelineFrame.current_carry choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 v0 v1 DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.Query.
   have OCarry:=DUTMemoryRequestPipelineFrame.DUTMemoryRequestPipelineFrame.current_carry choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 v0 v1 DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.Output.
   cbn[DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.reg]in QCarry,OCarry.
   exists(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1). split;first exact(ActualFlatEdgeView.ActualFlatEdgeView.view_root v1).
   split.
   + rewrite QCarry. exact(DUTMemoryRequestPipelineTransition.DUTMemoryRequestPipelineTransition.query_next_width_one v0).
   + split.
     * rewrite OCarry. exact(DUTMemoryRequestPipelineTransition.DUTMemoryRequestPipelineTransition.output_next_width_one v0).
     * split.
       -- rewrite QCarry. unfold EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.valid_credit,advance_query.
          case Next:(is_zero(Store.acc 3566%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0))));first reflexivity.
          case CaptureGuard:(is_zero(Store.acc 3729%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)));last by eexists.
          have Old:=query_busy_hold v0 QWidth Next CaptureGuard.
          unfold EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.valid_credit in QOwned. by rewrite Old in QOwned.
       -- rewrite OCarry. unfold EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.valid_credit,advance_output.
          case Next:(is_zero(Store.acc 3554%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0))));first reflexivity.
          case CaptureGuard:(is_zero(Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))).
          ++ have Old:=output_busy_hold v0 OWidth Next CaptureGuard.
             unfold EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.valid_credit in OOwned. by rewrite Old in OOwned.
          ++ have Old:=DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.output_capture_needs_query v0 CaptureGuard.
             unfold EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.valid_credit in QOwned. by rewrite Old in QOwned.
Qed.
Print Assumptions current_credits.
End EXMemoryRequestPipelineHistory.
