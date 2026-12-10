From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryReportQueueHistory DUTMemoryCacheTransition DUTMemoryCacheStateFrame EXMemoryReportJointWitness.
Module EXMemoryCacheCreditHistory.
Record capture := Capture{capture_cycle:nat;capture_store:Store.t;capture_ex_token:option nat}.
Definition advance k(state:LoCircuit.LoCircuit.module_state)tokens credit :=
 if is_zero(Store.acc 3436%num(LoCircuit.LoCircuit.next_registers state))then None else
 if is_zero(Store.acc 3436%num(LoCircuit.LoCircuit.current_values state))then Some(Capture k(LoCircuit.LoCircuit.current_values state)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens))else credit.
Definition valid_credit word (credit:option capture) :Prop :=if is_zero word then credit=None else exists e,credit=Some e.
Inductive history(q:MemoryQueueControlEdge.MemoryQueueControlEdge.queue)(choices:LoFormalExpr.LoFormalExpr.invalid_choices):nat->LoCircuit.LoCircuit.circuit_state->EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens->(nat->option Store.t)->option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture->seq(option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture)->option capture->Prop :=
| history_first : forall initial_inputs initial k inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)initial inputs states),
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] initial_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1 [::lo_module_0] 0%num [::] initial inputs false=Some states ->
 history q choices k states EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None [::]None
| history_next : forall k older i0 s0 i1 s1 tokens stores entry labels credit
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)(v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1),
 history q choices k s0 tokens stores entry labels credit ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1 [::lo_module_0] 0%num [::] s0 i1 false=Some s1 ->
 history q choices k.+1 s1(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)(EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store v0)stores)
 (EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)
 (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))(EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)labels)
 (advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens credit).
Theorem projects_same_queue q choices k states tokens stores entry labels credit :
 history q choices k states tokens stores entry labels credit ->EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices k states tokens stores entry labels.
Proof.
 move=> History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores entry labels credit v0 v1 History IH Evaluate].
 - exact(EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history_first q choices initial_inputs initial k inputs states view Initialize Evaluate).
 - exact(EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history_next q choices k older i0 s0 i1 s1 tokens stores entry labels v0 v1 IH Evaluate).
Qed.
Theorem same_queue_has_credit q choices k states tokens stores entry labels :
 EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices k states tokens stores entry labels ->exists credit,history q choices k states tokens stores entry labels credit.
Proof.
 move=> History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores entry labels v0 v1 History IH Evaluate].
 - exists None. exact(history_first q choices initial_inputs initial k inputs states view Initialize Evaluate).
 - destruct IH as[credit Previous]. eexists.
   exact(history_next q choices k older i0 s0 i1 s1 tokens stores entry labels credit v0 v1 Previous Evaluate).
Qed.
Theorem current_credit q choices k states tokens stores entry labels credit :
 history q choices k states tokens stores entry labels credit ->
 exists state,LoCircuit.LoCircuit.state_at [::]states=Some state /\ size(Store.acc 3436%num(LoCircuit.LoCircuit.current_values state))=3 /\
 valid_credit(Store.acc 3436%num(LoCircuit.LoCircuit.current_values state))credit.
Proof.
 move=> History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores entry labels credit v0 v1 History IH Evaluate].
 - exists(ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split;first exact(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
   have Zero:=DUTMemoryCacheStateFrame.DUTMemoryCacheStateFrame.first_edge_idle choices initial_inputs initial(LoFormalExpr.LoFormalExpr.Cycle k)inputs states view Initialize.
   change(Store.acc 3436%num(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false;false;false])in Zero.
   rewrite Zero. split;reflexivity.
 - destruct IH as[state[Root[Width Owned]]].
   have Same:=ActualFlatEdgeView.ActualFlatEdgeView.view_root v0. rewrite Root in Same. inversion Same;subst state.
   have Carry:=DUTMemoryCacheStateFrame.DUTMemoryCacheStateFrame.current_carry choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 v0 v1 DUTMemoryCacheStateFrame.DUTMemoryCacheStateFrame.lane.
   change(Store.acc 3436%num(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))=Store.acc 3436%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)))in Carry.
   exists(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1). split;first exact(ActualFlatEdgeView.ActualFlatEdgeView.view_root v1). split.
   + rewrite Carry. exact(DUTMemoryCacheTransition.DUTMemoryCacheTransition.next_width_three v0).
   + rewrite Carry. unfold valid_credit,advance.
     case Next:(is_zero(Store.acc 3436%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0))));first reflexivity.
     case Old:(is_zero(Store.acc 3436%num(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0))));first by eexists.
     unfold valid_credit in Owned. by rewrite Old in Owned.
Qed.
Lemma advance_cases k state tokens credit e :advance k state tokens credit=Some e ->
 credit=Some e \/(is_zero(Store.acc 3436%num(LoCircuit.LoCircuit.current_values state))=true /\
 is_zero(Store.acc 3436%num(LoCircuit.LoCircuit.next_registers state))=false /\e=Capture k(LoCircuit.LoCircuit.current_values state)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens)).
Proof.
 unfold advance. move=> At.
 case Next:(is_zero(Store.acc 3436%num(LoCircuit.LoCircuit.next_registers state)))in At;first discriminate At.
 case Old:(is_zero(Store.acc 3436%num(LoCircuit.LoCircuit.current_values state)))in At.
 - right. inversion At;subst e. repeat split;try assumption;reflexivity.
 - by left.
Qed.
Theorem capture_earlier q choices k states tokens stores entry labels credit :
 history q choices k states tokens stores entry labels credit ->forall e,credit=Some e ->capture_cycle e<k.
Proof.
 move=> History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores entry labels credit v0 v1 History IH Evaluate];move=> e At.
 - discriminate At.
 - have[Old|[Idle[Busy New]]]:=advance_cases _ _ _ _ _ At.
   + exact(ltn_trans(IH e Old)(ltnSn k)).
   + subst e. exact(ltnSn k).
Qed.
Definition witnessed q choices current_stores(e:capture):Prop :=
 exists older inputs states tokens stores entry labels credit,
 exists view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle(capture_cycle e))older inputs states,
 history q choices(capture_cycle e)states tokens stores entry labels credit /\
 capture_store e=ActualRegisterLane.ActualRegisterLane.lane_store view /\capture_ex_token e=EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens /\
 is_zero(Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 is_zero(Store.acc 3436%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false /\
 (forall id,id<capture_cycle e ->current_stores id=stores id).
Theorem same_origin_launch_witness q choices k states tokens stores entry labels credit :
 history q choices k states tokens stores entry labels credit ->forall e,credit=Some e ->witnessed q choices stores e.
Proof.
 move=> History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores entry labels credit v0 v1 History IH Evaluate];move=> e At.
 - discriminate At.
 - have[Old|[Idle[Busy New]]]:=advance_cases _ _ _ _ _ At.
   + have Age:=capture_earlier _ _ _ _ _ _ _ _ _ History e Old.
     destruct(IH e Old)as[past[inputs[pstates[ptokens[pstores[pentry[plabels[pcredit[pview[Previous[Source[Token[WasIdle[WasBusy Maps]]]]]]]]]]]]]].
     exists past,inputs,pstates,ptokens,pstores,pentry,plabels,pcredit,pview.
     split;first exact Previous. split;first exact Source. split;first exact Token.
     split;first exact WasIdle. split;first exact WasBusy.
     move=> id Bound. rewrite(EXMemoryReportJointWitness.EXMemoryReportJointWitness.record_issue_preserves_older k _ stores id(ltn_trans Bound Age)). exact(Maps id Bound).
   + subst e. exists older,i0,s0,tokens,stores,entry,labels,credit,v0.
     split;first exact History. split;first reflexivity. split;first reflexivity.
     split;first exact Idle. split;first exact Busy.
     move=> id Bound. exact(EXMemoryReportJointWitness.EXMemoryReportJointWitness.record_issue_preserves_older _ _ _ _ Bound).
Qed.
Print Assumptions current_credit.
Print Assumptions same_origin_launch_witness.
End EXMemoryCacheCreditHistory.
