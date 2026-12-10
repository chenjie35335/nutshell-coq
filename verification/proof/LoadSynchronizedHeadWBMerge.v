From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require LoadSynchronizedReceiptCompletion LoadAcceptedWBAncestorMerge MemoryQueueResetReference EXMemoryRetainedOrigin EXMemoryRetainedOwnerStable PipelineIncompleteNoFlush.
Module LoadSynchronizedHeadWBMerge.
Module S:=LoadSynchronizedReceiptCompletion.LoadSynchronizedReceiptCompletion.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module EF:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module O:=EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module D:=DUTLoadResultRoute.DUTLoadResultRoute.
Module Raw:=LoadAcceptedRawResponse.LoadAcceptedRawResponse.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Definition store {choices}(p:P.point choices):=A.lane_store(P.actual choices p).

Lemma advance_wb_source k values tokens id:
 T.wb_token(T.advance_tokens k values tokens)=Some id ->T.ex_token tokens=Some id.
Proof.
 unfold T.advance_tokens. cbn[T.wb_token].
 case:(is_zero(Store.acc 1297%num values)&&is_zero(Store.acc 8320%num values)&&~~is_zero(Store.acc 8256%num values));[trivial|discriminate].
Qed.
Lemma link_tokens q choices initial whole before after:
 P.link q choices initial whole before after ->
 P.tokens choices after=T.advance_tokens(P.cycle choices before)(store before)(P.tokens choices before).
Proof. move=>Link. destruct Link. reflexivity. Qed.
Lemma ex_wb_distinct q choices initial whole point id:
 PF.actual_execution q choices initial whole point ->
 T.ex_token(P.tokens choices point)=Some id ->T.wb_token(P.tokens choices point)=Some id ->False.
Proof.
 move=>Execution EX WB.
 have History:=LoadAcceptedWBAncestorMerge.LoadAcceptedWBAncestorMerge.execution_origin q choices initial whole point Execution.
 have[last Order]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices _ _ _
  (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ History).
 have Pair:O.precedes(T.wb_token(P.tokens choices point))(T.ex_token(P.tokens choices point)).
 { unfold O.token_order in Order. tauto. }
 unfold O.precedes in Pair. rewrite EX WB in Pair. lia.
Qed.

Lemma link_normal_fu choices inputs initial before response e id:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
  (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response ->
 P.entry choices response=Some e ->J.capture_token e=Some id ->
 T.ex_token(P.tokens choices response)=Some id ->
 is_zero(Store.acc 8256%num(store before))=true ->
 Store.acc 7967%num(store response)=from_nat 3 1.
Proof.
 move=>Initialize Along Link Entry Captured Slot Incomplete.
 destruct Link as[k older i0 s0 i1 s1 tok origin captured queued credit pending buffered v0 v1 Past Prefix History].
 cbn[P.point_of P.entry P.tokens P.actual store]in Entry,Slot,Incomplete|-*.
 have Witness:=EXMemoryRetainedOrigin.EXMemoryRetainedOrigin.current_capture_witness _ _ _ _ _ _ _ _ _ _ _ _ _ History e Entry.
 have Reached:=EXMemoryRetainedOrigin.EXMemoryRetainedOrigin.current_capture_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History e Entry.
 have[Flush Rest]:=PipelineIncompleteNoFlush.PipelineIncompleteNoFlush.incomplete_next_no_flush
  choices(F.Cycle k)(F.Cycle k.+1)older i0 s0 i1 s1 v0 v1 Incomplete.
 exact(proj1(EXMemoryRetainedOwnerStable.EXMemoryRetainedOwnerStable.owner_preserves_alignment
  Q.LoadQueue choices inputs initial k.+1 s1 _ _ _ _ _ _ _ (F.Cycle k.+1)s0 i1 v1 e id
  Initialize Along History Witness Reached Captured Slot Flush)).
Qed.

Lemma link_fu1_data q choices initial whole response after:
 P.link q choices initial whole response after ->
 Store.acc 8256%num(store response)=[::true] ->Store.acc 7967%num(store response)=from_nat 3 1 ->
 Store.acc 8025%num(store after)=D.selected_data(store response).
Proof.
 move=>Link Consume FU. destruct Link as[k older i0 s0 i1 s1 tok origin captured queued credit pending buffered v0 v1 Past Prefix History].
 cbn[P.point_of P.actual store]in Consume,FU|-*.
 apply(D.actual_fu1_writeback choices(F.Cycle k)(F.Cycle k.+1)older i0 s0 i1 s1 v0 v1);last exact FU.
 by rewrite Consume.
Qed.
Lemma link_accepted_data choices initial whole before response:
 P.link Q.LoadQueue choices initial whole before response ->
 MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of Q.LoadQueue(V.view_state(P.actual choices response)))=true ->
 D.selected_data(store response)=Raw.accepted_result(store response)
  (LoadDataQueueContents.LoadDataQueueContents.payload(V.view_state(P.actual choices response))).
Proof.
 move=>Link Enqueue. destruct Link as[k older i0 s0 i1 s1 tok origin captured queued credit pending buffered v0 v1 Past Prefix History].
 cbn[P.point_of P.actual store]in Enqueue|-*.
 apply(Raw.accepted_route choices(F.Cycle k)(F.Cycle k.+1)older i0 s0 i1 s1 v0 v1).
 apply EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.lsb_true_nonzero.
 change(lsb(Store.acc 9358%num(A.lane_store v1))=true)in Enqueue. exact Enqueue.
Qed.

(* The label/owner and ancestor links are recovered inside completed_birth,
   whose only external construction is the real original Run builder. *)
Theorem labeled_head_wb_merge choices inputs initial current captured value id:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
  (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 S.completed_birth choices inputs initial current(Some captured,value) ->
 J.capture_token captured=Some id ->T.wb_token(P.tokens choices current)=Some id ->
 exists before response steps,
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response /\
 P.ancestor Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)steps response current /\
 P.entry choices response=Some captured /\
 value=LoadDataQueueContents.LoadDataQueueContents.payload(V.view_state(P.actual choices response)) /\
 (T.ex_token(P.tokens choices response)<>Some id \/
  is_zero(Store.acc 8256%num(store before))=false \/
  Store.acc 45304%num(store response)=[::true] \/
  Store.acc 8025%num(store current)=Raw.accepted_result(store response)value).
Proof.
 move=>Initialize Along[before[response[steps[Born[Path[Normal[Enqueue[Label[Value Completion]]]]]]]]] Token CurrentWB.
 destruct Completion as[e[owner[issue[Entry[Captured[Recorded Cases]]]]]].
 change(Some captured=P.entry choices response)in Label.
 change(value=LoadDataQueueContents.LoadDataQueueContents.payload(V.view_state(P.actual choices response)))in Value.
 rewrite Entry in Label. injection Label as Same. subst e.
 rewrite Token in Captured. injection Captured as Same. subst owner.
 exists before,response,steps. split;first exact Born. split;first exact Path. split;first exact Entry. split;first exact Value.
 destruct Cases as[Departed|[Previous|[Partial|[Consume WBNext]]]].
 - left. exact Departed.
 - right;left. exact Previous.
 - right;right;left. exact Partial.
 - case Incomplete:(is_zero(Store.acc 8256%num(store before)));last by right;left.
   right;right;right.
   have Reset:is_zero(Store.acc 1297%num(store response))=true.
   { rewrite -(MemoryQueueResetReference.MemoryQueueResetReference.normal_reference_reset(P.actual choices response)Q.LoadQueue). exact Normal. }
   rewrite Reset in WBNext.
   have Slot:=advance_wb_source(P.cycle choices response)(store response)(P.tokens choices response)id WBNext.
   have FU:=link_normal_fu choices inputs initial before response captured id Initialize Along Born Entry Token Slot Incomplete.
   have SourceExecution:=PF.link_right_execution Q.LoadQueue choices initial
    (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response Born.
   have[Fresh|[next[rest[Steps[Link Tail]]]]]:=S.birth_outgoing Q.LoadQueue choices initial
    (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)steps response current Path.
   + destruct Fresh as[Zero Same]. subst current. exfalso.
     exact(ex_wb_distinct Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response id SourceExecution Slot CurrentWB).
   + have NextWB:T.wb_token(P.tokens choices next)=Some id.
     { rewrite(link_tokens Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response next Link). exact WBNext. }
     have NextExecution:=PF.link_right_execution Q.LoadQueue choices initial
      (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response next Link.
     have History:=LoadAcceptedWBAncestorMerge.LoadAcceptedWBAncestorMerge.execution_origin
      Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)next NextExecution.
     have[Zero Same]:=LoadWBResponseTimestamp.LoadWBResponseTimestamp.same_wb_point
      Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)rest next current id Tail History NextWB CurrentWB.
     rewrite -Same(link_fu1_data Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response next Link Consume FU).
     rewrite(link_accepted_data choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response Born Enqueue)Value.
     reflexivity.
Qed.
Print Assumptions labeled_head_wb_merge.
End LoadSynchronizedHeadWBMerge.
