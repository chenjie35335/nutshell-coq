From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require LoadDataQueueContents LoadDataQueueReaderView EXMemoryReportQueueHistory MemoryQueueHistory.
Module LoadDataReceiptHistory.











Definition record:Type:=(option NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture*bits)%type.
Definition erase(records:seq record):=map fst records.
Definition data(records:seq record):=map snd records.
Definition advance ev entry value(records:seq record):=NutProof.LoadDataQueueContents.LoadDataQueueContents.advance ev(entry,value)records.
Lemma erase_advance ev entry value records:
 erase(advance ev entry value records)=NutProof.EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels ev entry(erase records).
Proof. unfold erase,advance. rewrite NutProof.LoadDataQueueContents.LoadDataQueueContents.map_advance. reflexivity. Qed.
Lemma data_advance ev entry value records:
 data(advance ev entry value records)=NutProof.LoadDataQueueContents.LoadDataQueueContents.advance ev value(data records).
Proof. unfold data,advance. exact(NutProof.LoadDataQueueContents.LoadDataQueueContents.map_advance snd ev(entry,value)records). Qed.
Inductive history(choices:firrtl.LoFormalExpr.LoFormalExpr.invalid_choices):nat->firrtl.LoCircuit.LoCircuit.circuit_state->EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens->(nat->option Store.t)->option NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture->seq record->Prop:=
| first:forall initial_inputs initial k inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)initial inputs states),
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]initial inputs false=Some states ->
 history choices k states EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]
| next:forall k older i0 s0 i1 s1 tokens stores entry records
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)(v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1),
 history choices k s0 tokens stores entry records ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 history choices k.+1 s1(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)
 (EXFunctionHistory.EXFunctionHistory.record_issue k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)stores)(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)
 (advance(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)(NutProof.LoadDataQueueContents.LoadDataQueueContents.payload(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))records).
Theorem erase_history choices k states tokens stores entry records:
 history choices k states tokens stores entry records ->NutProof.EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices k states tokens stores entry(erase records).
Proof.
 move=>History. induction History as
 [initial_inputs initial k inputs states view Initialize Run|
 k older i0 s0 i1 s1 tokens stores entry records v0 v1 Past IH Run].
 - exact(NutProof.EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history_first NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial_inputs initial k inputs states view Initialize Run).
 - rewrite erase_advance. exact(NutProof.EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history_next NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices k older i0 s0 i1 s1 tokens stores entry(erase records)v0 v1 IH Run).
Qed.
Theorem lift_existing choices k states tokens stores entry labels:
 NutProof.EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices k states tokens stores entry labels ->
 exists records,history choices k states tokens stores entry records /\erase records=labels.
Proof.
 move=>History. induction History as
 [initial_inputs initial k inputs states view Initialize Run|
 k older i0 s0 i1 s1 tokens stores entry labels v0 v1 Past IH Run].
 - exists[::]. split;last reflexivity. exact(first choices initial_inputs initial k inputs states view Initialize Run).
 - destruct IH as[records[New Erased]].
   exists(advance(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)(NutProof.LoadDataQueueContents.LoadDataQueueContents.payload(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))records).
   split;first exact(next choices k older i0 s0 i1 s1 tokens stores entry records v0 v1 New Run).
   by rewrite erase_advance Erased.
Qed.
Theorem actual_contents choices k states tokens stores entry records:
 history choices k states tokens stores entry records ->
 exists state,firrtl.LoCircuit.LoCircuit.state_at[::]states=Some state /\NutProof.LoadDataQueueContents.LoadDataQueueContents.next_contents state=data records.
Proof.
 move=>History. induction History as
 [initial_inputs initial k inputs states view Initialize Run|
 k older i0 s0 i1 s1 tokens stores entry records v0 v1 Past IH Run].
 - exists(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split;first exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
   exact(NutProof.LoadDataQueueContents.LoadDataQueueContents.initialized_first_empty choices initial_inputs initial k inputs states view Initialize Run).
 - destruct IH as[state[Root Contents]].
   have Actual:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0. rewrite Root in Actual. injection Actual as Same. subst state.
   exists(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1). split;first exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v1).
   by rewrite(NutProof.LoadDataQueueContents.LoadDataQueueContents.successful_state_step choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 v0 v1 Run)Contents data_advance.
Qed.
Theorem actual_widths choices k states tokens stores entry records:
 history choices k states tokens stores entry records ->List.Forall(fun item:record=>size item.2=64)records.
Proof.
 move=>History. induction History as
 [initial_inputs initial k inputs states view Initialize Run|
 k older i0 s0 i1 s1 tokens stores entry records v0 v1 Past IH Run].
 - constructor.
 - apply NutProof.LoadDataQueueContents.LoadDataQueueContents.advance_forall;first exact IH.
   change(size(NutProof.LoadDataQueueContents.LoadDataQueueContents.payload(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))=64).
   by rewrite /NutProof.LoadDataQueueContents.LoadDataQueueContents.payload NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
(* Classification, not an external nonempty assumption. Every represented
   head is the earliest accepted surviving report, including its old label. *)
Theorem actual_output_cases choices k older i0 s0 i1 s1 tokens stores entry records
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1):
 history choices k s0 tokens stores entry records ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 records=[::] \/exists label value tail,records=(label,value)::tail /\Store.acc 9132%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=value.
Proof.
 move=>History Run.
 have[state[Root Contents]]:=actual_contents choices k s0 tokens stores entry records History.
 have Actual:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before. rewrite Root in Actual. injection Actual as Same. subst state.
 have Widths:=actual_widths choices k s0 tokens stores entry records History.
 destruct records as[|[label value]tail];first by left.
 right. exists label,value,tail. split;first reflexivity.
 have Width:=List.Forall_inv Widths. change(size value=64)in Width.
 have[e[d[f[iv[ready Facts]]]]]:=NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.successful_control_edge NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 before after.
 cbn zeta in Facts. destruct Facts as[Ve[Vd[Vf Rest]]].
 have ActualDeq:=Vd.
 rewrite(NutProof.MemoryQueueHistory.MemoryQueueHistory.current_carry choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 before after(NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.enq_lane NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue))in Ve.
 rewrite(NutProof.MemoryQueueHistory.MemoryQueueHistory.current_carry choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 before after(NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.deq_lane NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue))in Vd.
 rewrite(NutProof.MemoryQueueHistory.MemoryQueueHistory.current_carry choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 before after(NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.full_lane NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue))in Vf.
 unfold NutProof.LoadDataQueueContents.LoadDataQueueContents.next_contents in Contents. rewrite Ve Vd Vf in Contents.
 have Head:=NutProof.LoadDataQueueContents.LoadDataQueueContents.head_from_contents e d f(NutProof.LoadDataQueueContents.LoadDataQueueContents.cell(firrtl.LoCircuit.LoCircuit.next_memories(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)))value(data tail)Contents.
 have Read:=LoadDataQueueReaderView.LoadDataQueueReaderView.actual_output_oldmemory choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1 after Run.
 unfold MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.old_memories in Read. rewrite(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before)ActualDeq in Read.
 change(Store.acc 9132%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(NutProof.LoadDataQueueContents.LoadDataQueueContents.cell(firrtl.LoCircuit.LoCircuit.next_memories(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before))d))in Read.
 rewrite Read Head. exact(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ Width).
Qed.
End LoadDataReceiptHistory.
