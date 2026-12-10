From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require LoadDataQueueContents LoadDataQueueReaderView EXMemoryReportQueueHistory MemoryQueueHistory.
Module LoadDataReceiptHistory.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module H:=MemoryQueueHistory.MemoryQueueHistory.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module Old:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.
Module D:=LoadDataQueueContents.LoadDataQueueContents.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition record:Type:=(option J.capture*bits)%type.
Definition erase(records:seq record):=map fst records.
Definition data(records:seq record):=map snd records.
Definition advance ev entry value(records:seq record):=D.advance ev(entry,value)records.
Lemma erase_advance ev entry value records:
 erase(advance ev entry value records)=Old.advance_labels ev entry(erase records).
Proof. unfold erase,advance. rewrite D.map_advance. reflexivity. Qed.
Lemma data_advance ev entry value records:
 data(advance ev entry value records)=D.advance ev value(data records).
Proof. unfold data,advance. exact(D.map_advance snd ev(entry,value)records). Qed.
Inductive history(choices:F.invalid_choices):nat->C.circuit_state->EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens->(nat->option Store.t)->option J.capture->seq record->Prop:=
| first:forall initial_inputs initial k inputs states
 (view:V.edge_view choices(F.Cycle k)initial inputs states),
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 R.eval_module choices(F.Cycle k)1[::lo_module_0]0%num[::]initial inputs false=Some states ->
 history choices k states EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]
| next:forall k older i0 s0 i1 s1 tokens stores entry records
 (v0:V.edge_view choices(F.Cycle k)older i0 s0)(v1:V.edge_view choices(F.Cycle k.+1)s0 i1 s1),
 history choices k s0 tokens stores entry records ->
 R.eval_module choices(F.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 history choices k.+1 s1(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(A.lane_store v0)tokens)
 (EXFunctionHistory.EXFunctionHistory.record_issue k(A.lane_store v0)stores)(J.advance k(A.lane_store v0)tokens entry)
 (advance(H.event_of Q.LoadQueue(V.view_state v1))(J.advance k(A.lane_store v0)tokens entry)(D.payload(V.view_state v1))records).
Theorem erase_history choices k states tokens stores entry records:
 history choices k states tokens stores entry records ->Old.history Q.LoadQueue choices k states tokens stores entry(erase records).
Proof.
 move=>History. induction History as
 [initial_inputs initial k inputs states view Initialize Run|
 k older i0 s0 i1 s1 tokens stores entry records v0 v1 Past IH Run].
 - exact(Old.history_first Q.LoadQueue choices initial_inputs initial k inputs states view Initialize Run).
 - rewrite erase_advance. exact(Old.history_next Q.LoadQueue choices k older i0 s0 i1 s1 tokens stores entry(erase records)v0 v1 IH Run).
Qed.
Theorem lift_existing choices k states tokens stores entry labels:
 Old.history Q.LoadQueue choices k states tokens stores entry labels ->
 exists records,history choices k states tokens stores entry records /\erase records=labels.
Proof.
 move=>History. induction History as
 [initial_inputs initial k inputs states view Initialize Run|
 k older i0 s0 i1 s1 tokens stores entry labels v0 v1 Past IH Run].
 - exists[::]. split;last reflexivity. exact(first choices initial_inputs initial k inputs states view Initialize Run).
 - destruct IH as[records[New Erased]].
   exists(advance(H.event_of Q.LoadQueue(V.view_state v1))(J.advance k(A.lane_store v0)tokens entry)(D.payload(V.view_state v1))records).
   split;first exact(next choices k older i0 s0 i1 s1 tokens stores entry records v0 v1 New Run).
   by rewrite erase_advance Erased.
Qed.
Theorem actual_contents choices k states tokens stores entry records:
 history choices k states tokens stores entry records ->
 exists state,C.state_at[::]states=Some state /\D.next_contents state=data records.
Proof.
 move=>History. induction History as
 [initial_inputs initial k inputs states view Initialize Run|
 k older i0 s0 i1 s1 tokens stores entry records v0 v1 Past IH Run].
 - exists(V.view_state view). split;first exact(V.view_root view).
   exact(D.initialized_first_empty choices initial_inputs initial k inputs states view Initialize Run).
 - destruct IH as[state[Root Contents]].
   have Actual:=V.view_root v0. rewrite Root in Actual. injection Actual as Same. subst state.
   exists(V.view_state v1). split;first exact(V.view_root v1).
   by rewrite(D.successful_state_step choices(F.Cycle k)(F.Cycle k.+1)older i0 s0 i1 s1 v0 v1 Run)Contents data_advance.
Qed.
Theorem actual_widths choices k states tokens stores entry records:
 history choices k states tokens stores entry records ->List.Forall(fun item:record=>size item.2=64)records.
Proof.
 move=>History. induction History as
 [initial_inputs initial k inputs states view Initialize Run|
 k older i0 s0 i1 s1 tokens stores entry records v0 v1 Past IH Run].
 - constructor.
 - apply D.advance_forall;first exact IH.
   change(size(D.payload(V.view_state v1))=64).
   by rewrite /D.payload P.fit_uint_low size_low.
Qed.
(* Classification, not an external nonempty assumption. Every represented
   head is the earliest accepted surviving report, including its old label. *)
Theorem actual_output_cases choices k older i0 s0 i1 s1 tokens stores entry records
 (before:V.edge_view choices(F.Cycle k)older i0 s0)(after:V.edge_view choices(F.Cycle k.+1)s0 i1 s1):
 history choices k s0 tokens stores entry records ->
 R.eval_module choices(F.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 records=[::] \/exists label value tail,records=(label,value)::tail /\Store.acc 9132%num(A.lane_store after)=value.
Proof.
 move=>History Run.
 have[state[Root Contents]]:=actual_contents choices k s0 tokens stores entry records History.
 have Actual:=V.view_root before. rewrite Root in Actual. injection Actual as Same. subst state.
 have Widths:=actual_widths choices k s0 tokens stores entry records History.
 destruct records as[|[label value]tail];first by left.
 right. exists label,value,tail. split;first reflexivity.
 have Width:=List.Forall_inv Widths. change(size value=64)in Width.
 have[e[d[f[iv[ready Facts]]]]]:=Q.successful_control_edge Q.LoadQueue choices(F.Cycle k)(F.Cycle k.+1)older i0 s0 i1 s1 before after.
 cbn zeta in Facts. destruct Facts as[Ve[Vd[Vf Rest]]].
 have ActualDeq:=Vd.
 rewrite(H.current_carry choices(F.Cycle k)(F.Cycle k.+1)older i0 s0 i1 s1 before after(Q.enq_lane Q.LoadQueue))in Ve.
 rewrite(H.current_carry choices(F.Cycle k)(F.Cycle k.+1)older i0 s0 i1 s1 before after(Q.deq_lane Q.LoadQueue))in Vd.
 rewrite(H.current_carry choices(F.Cycle k)(F.Cycle k.+1)older i0 s0 i1 s1 before after(Q.full_lane Q.LoadQueue))in Vf.
 unfold D.next_contents in Contents. rewrite Ve Vd Vf in Contents.
 have Head:=D.head_from_contents e d f(D.cell(C.next_memories(V.view_state before)))value(data tail)Contents.
 have Read:=LoadDataQueueReaderView.LoadDataQueueReaderView.actual_output_oldmemory choices(F.Cycle k.+1)s0 i1 s1 after Run.
 unfold MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.old_memories in Read. rewrite(V.view_root before)ActualDeq in Read.
 change(Store.acc 9132%num(A.lane_store after)=C.fit(Fuint 64)(D.cell(C.next_memories(V.view_state before))d))in Read.
 rewrite Read Head. exact(P.fit_at_width 64 _ Width).
Qed.
End LoadDataReceiptHistory.
