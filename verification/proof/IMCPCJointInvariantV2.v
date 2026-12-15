From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCExpectedCursorLedger IMCFetchActivePendingHistory IMCFetchRequestSourceList FetchRequestSourceChainMath FrontendDecoderOwnerLedger IMCCaptureControlFacts IMWeakPCFrontier IMCNoExceptionExecutionDomain.
From NutProof Require IMCPCJointInvariantDraft IBFWaitingFirstConsumer IBFWait3PredictionInputCompatibility.
Module IMCPCJointInvariantV2.
Import IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.

(* Pending debt is tied to the actual producer, its successor edge and a
   no-capture/no-cancel path. It cannot be filled by an arbitrary reached store.
   Further producer classes require explicit constructors and preservation proofs. *)
Inductive pending_cause choices initial whole(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)(expected cursor:bits):raw_cause->Prop:=
| wait3_pending:forall before first records,
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before first ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)) ->
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=from_nat 2 3 ->
 IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.quiet choices initial whole first current ->
 low 39 expected=low 39(Store.acc 51298%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 low 39 cursor=low 39(Store.acc 46564%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 pending_cause choices initial whole current expected cursor
 (Wait3Handoff(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))
 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))).
Lemma quiet_trans choices initial whole first middle current:
 IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.quiet choices initial whole first middle ->IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.quiet choices initial whole middle current ->
 IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.quiet choices initial whole first current.
Proof.
 move=>Prefix Path. induction Path as[current|start before after records Path IH Run Link Eval Reset Flush NoCapture].
 - exact Prefix.
 - exact(IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.advance choices initial whole first before after records(IH Prefix)Run Link Eval Reset Flush NoCapture).
Qed.
Theorem pending_transport choices initial whole before after expected cursor cause:
 pending_cause choices initial whole before expected cursor cause ->
 IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.quiet choices initial whole before after ->pending_cause choices initial whole after expected cursor cause.
Proof.
 move=>Birth Path. destruct Birth as[producer first records Run Link Capture State Quiet Expected Cursor].
 eapply wait3_pending;try eassumption.
 exact(quiet_trans choices initial whole first before after Quiet Path).
Qed.
Definition cell_cause_origin choices initial whole(c:cell)(cause:raw_cause):Prop:=
 exists child records expected cursor,
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole child records /\IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices child)) /\
 capture_id c = EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices child /\capture_store c=ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices child) /\
 pending_cause choices initial whole child expected cursor cause /\
 low 39(Store.acc 51299%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices child)))=low 39 cursor.
Theorem pending_to_actual_cell choices initial whole child records expected cursor cause stage:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole child records ->IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices child)) ->
 pending_cause choices initial whole child expected cursor cause ->
 low 39(Store.acc 51299%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices child)))=low 39 cursor ->
 cell_cause_origin choices initial whole(CFCell(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices child)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices child))stage[::cause])cause.
Proof.
 move=>Run Capture Birth ChildPC. exists child,records,expected,cursor.
 split;first exact Run. split;first exact Capture.
 split;first reflexivity. split;first reflexivity. exact(conj Birth ChildPC).
Qed.
Theorem cell_cause_transport choices initial whole c cause next_stage next_causes:
 cell_cause_origin choices initial whole c cause ->
 cell_cause_origin choices initial whole(CFCell(capture_id c)(capture_store c)next_stage next_causes)cause.
Proof. exact(fun Origin=>Origin). Qed.
Fixpoint terminal_expected(expected:bits)(cells:seq cell):bits:=match cells with
 |[::]=>expected|c::rest=>terminal_expected(cell_prediction c)rest end.
Fixpoint cells_from_pending(expected:bits)(cells:seq cell)(cursor:bits)(debts:seq raw_cause):Prop:=match cells with
 |[::]=>low 39 expected=low 39 cursor \/exists cause,List.In cause debts /\~raw_compatibility cause
 |c::rest=>(cell_pc c=low 39 expected \/bad_cause c) /\cells_from_pending(cell_prediction c)rest cursor debts
 end.
Theorem wait3_terminal_birth choices initial whole before first records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before first ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)) ->
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=from_nat 2 3 ->
 let cause:=Wait3Handoff(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))
 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))in
 let prediction:=Store.acc 51298%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))in
 let anchor:=Store.acc 46564%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))in
 pending_cause choices initial whole first prediction anchor cause /\
 cells_from_pending prediction [::] anchor [::cause].
Proof.
 move=>Run Link Capture State /=. split.
 - eapply wait3_pending;try eassumption;try reflexivity. exact(IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.same choices initial whole first).
 - case: (boolP(low 39(Store.acc 51286%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))==low 39(Store.acc 46564%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))))=>/eqP Compatible.
   + left. have[_[_[_[Mask _]]]]:=IMCCaptureControlFacts.IMCCaptureControlFacts.actual_capture choices initial whole before records Run Capture.
     have Equal:=proj2(IBFWait3PredictionInputCompatibility.IBFWait3PredictionInputCompatibility.actual_iff(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)State Mask)Compatible.
     by rewrite Equal.
   + right. eexists. split;first by left. exact Compatible.
Qed.
Record joint choices initial whole(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Type:={
 expected:bits;
 last_retired:option IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.receipt;
 actual_effect_replay:IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.replay choices initial whole current expected last_retired;
 expected_reference:IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reference_match choices current expected;
 cache:FetchRequestTagHistory.FetchRequestTagHistory.source;
 relay:FetchRequestTagHistory.FetchRequestTagHistory.source;
 physical_q:FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.queue;
 physical_seed:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices;
 pending:FetchRequestTagHistory.FetchRequestTagHistory.source;
 physical_history:IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole current cache relay physical_q physical_seed pending;
 owners:nat->DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin;
 front_entry:DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin;
 front_last:option nat;
 front_origins:nat->DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.packet_origin;
 front_items:seq DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.packet_origin;
 front_sources:nat->DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin;
 frontend_history:FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current front_entry front_last front_origins front_items front_sources owners;
 cells:seq cell;
 cursor:cursor_claim;
 live_complete:map(fun c=>Some(capture_id c,capture_store c))cells=
 live_origins choices current front_entry front_items front_sources owners;
 live_sources:forall c,List.In c cells ->source_binding choices initial whole current owners c;
 live_order:StronglySorted(fun a b=>Nat.lt(capture_id a)(capture_id b))cells;
 writeback_source:wb_binding choices current cells;
 execute_source:ex_binding choices current cells;
 cursor_source:cursor_realized choices current physical_q pending cursor;
 cell_causes_actual:forall c,List.In c cells ->forall cause,List.In cause(cell_causes c) ->cell_cause_origin choices initial whole c cause;
 cursor_causes:seq raw_cause;
 cursor_causes_actual:forall cause,List.In cause cursor_causes ->
 pending_cause choices initial whole current (terminal_expected expected cells)(next_cf_pc cursor)cause;
 captured_pc_chain:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 cells_from_pending expected cells(next_cf_pc cursor)cursor_causes
}.
(* The observed head lemma does not consume terminal cursor debt. A debt
   must first move to a genuinely captured cell before it can affect WB. *)
Theorem observed_writeback_pc choices initial whole current
 (state:joint choices initial whole current) owner:
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.wb_observed choices initial whole current owner ->
 (forall c,List.In c(cells _ _ _ _ state) ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.observed_raw_compatibility choices initial whole current c) ->
 low 39(Store.acc 7919%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=low 39(expected _ _ _ _ state).
Proof.
 move=>Reset Owner Observed Compatible.
 have[c[rest[Cells[Stage PC]]]]:=writeback_source _ _ _ _ state owner Owner.
 have Chain:=captured_pc_chain _ _ _ _ state Reset.
 rewrite Cells /= in Chain.
 have[Head _]:=Chain.
 have Member:List.In c(cells _ _ _ _ state) by rewrite Cells;left.
 have OwnerCell:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_owner c=Some owner by rewrite/IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_owner Stage.
 have Raw:=Compatible c Member owner OwnerCell Observed.
 case:Head=>[Good|[cause[InCause Bad]]].
 - by rewrite PC Good.
 - exfalso. exact(Bad(Raw cause InCause)).
Qed.
Lemma legacy_chain expected cells cursor:
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cells_from expected cells cursor ->cells_from_pending expected cells cursor [::].
Proof.
 elim:cells expected=>[|c rest IH]expected /=.
 - by left.
 - move=>[Head Tail]. split;first exact Head. exact(IH _ Tail).
Qed.
Print Assumptions observed_writeback_pc.
End IMCPCJointInvariantV2.
