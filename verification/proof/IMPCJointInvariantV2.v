From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCExpectedCursorLedger IMFetchActivePendingHistory IMFetchRequestSourceList FetchRequestSourceChainMath FrontendDecoderOwnerLedger IMCFNoCaptureSpan IMWeakPCFrontier IMNoExceptionExecutionDomain.
From NutProof Require IMPCJointInvariantDraft IBFWaitingFirstConsumer IMWait3CursorStep.
Module IMPCJointInvariantV2.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Import J.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module L:=IMFetchRequestSourceList.IMFetchRequestSourceList.
Module M:=FetchRequestSourceChainMath.FetchRequestSourceChainMath.
Module F:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
Module Reach:=DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.
Module Width:=IMWeakPCFrontier.IMWeakPCFrontier.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module PH:=DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.
Module O:=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.

Module W:=IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.
(* Pending debt is tied to the actual producer, its successor edge and a
   no-capture/no-cancel path. It cannot be filled by an arbitrary reached store.
   Further producer classes require explicit constructors and preservation proofs. *)
Inductive pending_cause choices initial whole(current:P.point choices)(expected cursor:bits):raw_cause->Prop:=
| wait3_pending:forall before first records,
 S.execution choices initial whole before records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before first ->
 F.capturing(A.lane_store(P.actual choices before)) ->
 Store.acc 51294%num(A.lane_store(P.actual choices before))=from_nat 2 3 ->
 W.quiet choices initial whole first current ->
 low 39 expected=low 39(Store.acc 51298%num(A.lane_store(P.actual choices before))) ->
 low 39 cursor=low 39(Store.acc 46564%num(A.lane_store(P.actual choices before))) ->
 pending_cause choices initial whole current expected cursor
 (Wait3Handoff(P.cycle choices before)(A.lane_store(P.actual choices before))
 (P.cycle choices before)(A.lane_store(P.actual choices before))).
Lemma quiet_trans choices initial whole first middle current:
 W.quiet choices initial whole first middle ->W.quiet choices initial whole middle current ->
 W.quiet choices initial whole first current.
Proof.
 move=>Prefix Path. induction Path as[current|start before after records Path IH Run Link Eval Reset Flush NoCapture].
 - exact Prefix.
 - exact(W.advance choices initial whole first before after records(IH Prefix)Run Link Eval Reset Flush NoCapture).
Qed.
Theorem pending_transport choices initial whole before after expected cursor cause:
 pending_cause choices initial whole before expected cursor cause ->
 W.quiet choices initial whole before after ->pending_cause choices initial whole after expected cursor cause.
Proof.
 move=>Birth Path. destruct Birth as[producer first records Run Link Capture State Quiet Expected Cursor].
 eapply wait3_pending;try eassumption.
 exact(quiet_trans choices initial whole first before after Quiet Path).
Qed.
Definition cell_cause_origin choices initial whole(c:cell)(cause:raw_cause):Prop:=
 exists child records expected cursor,
 S.execution choices initial whole child records /\F.capturing(A.lane_store(P.actual choices child)) /\
 capture_id c = P.cycle choices child /\capture_store c=A.lane_store(P.actual choices child) /\
 pending_cause choices initial whole child expected cursor cause /\
 low 39(Store.acc 51299%num(A.lane_store(P.actual choices child)))=low 39 cursor.
Theorem pending_to_actual_cell choices initial whole child records expected cursor cause stage:
 S.execution choices initial whole child records ->F.capturing(A.lane_store(P.actual choices child)) ->
 pending_cause choices initial whole child expected cursor cause ->
 low 39(Store.acc 51299%num(A.lane_store(P.actual choices child)))=low 39 cursor ->
 cell_cause_origin choices initial whole(CFCell(P.cycle choices child)(A.lane_store(P.actual choices child))stage[::cause])cause.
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
 S.execution choices initial whole before records ->FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain choices initial whole ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before first ->
 F.capturing(A.lane_store(P.actual choices before)) ->
 Store.acc 51294%num(A.lane_store(P.actual choices before))=from_nat 2 3 ->
 let cause:=Wait3Handoff(P.cycle choices before)(A.lane_store(P.actual choices before))
 (P.cycle choices before)(A.lane_store(P.actual choices before))in
 let prediction:=Store.acc 51298%num(A.lane_store(P.actual choices before))in
 let anchor:=Store.acc 46564%num(A.lane_store(P.actual choices before))in
 pending_cause choices initial whole first prediction anchor cause /\
 cells_from_pending prediction [::] anchor [::cause].
Proof.
 move=>Run Domain Link Capture State /=. split.
 - eapply wait3_pending;try eassumption;try reflexivity. exact(W.same choices initial whole first).
 - case: (boolP(low 39(Store.acc 51286%num(A.lane_store(P.actual choices before)))==low 39(Store.acc 46564%num(A.lane_store(P.actual choices before)))))=>/eqP Compatible.
   + left. have Equal:=proj2(IMWait3CursorStep.IMWait3CursorStep.prediction_iff choices initial whole before records Run Domain Capture State)Compatible.
     by rewrite Equal.
   + right. eexists. split;first by left. exact Compatible.
Qed.
Record joint choices initial whole(current:P.point choices):Type:={
 expected:bits;
 last_retired:option E.receipt;
 actual_effect_replay:E.replay choices initial whole current expected last_retired;
 expected_reference:E.reference_match choices current expected;
 cache:FetchRequestTagHistory.FetchRequestTagHistory.source;
 relay:FetchRequestTagHistory.FetchRequestTagHistory.source;
 physical_q:FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.queue;
 physical_seed:P.point choices;
 pending:FetchRequestTagHistory.FetchRequestTagHistory.source;
 physical_history:H.history choices initial whole current cache relay physical_q physical_seed pending;
 owners:nat->DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin;
 front_entry:PH.origin;
 front_last:option nat;
 front_origins:nat->O.packet_origin;
 front_items:seq O.packet_origin;
 front_sources:nat->PH.origin;
 frontend_history:G.flow choices initial whole current front_entry front_last front_origins front_items front_sources owners;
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
 captured_pc_chain:is_zero(Store.acc 1297%num(A.lane_store(P.actual choices current)))=true ->
 cells_from_pending expected cells(next_cf_pc cursor)cursor_causes
}.
(* The observed head lemma does not consume terminal cursor debt. A debt
   must first move to a genuinely captured cell before it can affect WB. *)
Theorem observed_writeback_pc choices initial whole current
 (state:joint choices initial whole current) owner:
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices current)))=true ->
 T.wb_token(P.tokens choices current)=Some owner ->
 J.wb_observed choices initial whole current owner ->
 (forall c,List.In c(cells _ _ _ _ state) ->J.observed_raw_compatibility choices initial whole current c) ->
 low 39(Store.acc 7919%num(A.lane_store(P.actual choices current)))=low 39(expected _ _ _ _ state).
Proof.
 move=>Reset Owner Observed Compatible.
 have[c[rest[Cells[Stage PC]]]]:=writeback_source _ _ _ _ state owner Owner.
 have Chain:=captured_pc_chain _ _ _ _ state Reset.
 rewrite Cells /= in Chain.
 have[Head _]:=Chain.
 have Member:List.In c(cells _ _ _ _ state) by rewrite Cells;left.
 have OwnerCell:J.cell_owner c=Some owner by rewrite/J.cell_owner Stage.
 have Raw:=Compatible c Member owner OwnerCell Observed.
 case:Head=>[Good|[cause[InCause Bad]]].
 - by rewrite PC Good.
 - exfalso. exact(Bad(Raw cause InCause)).
Qed.
Lemma legacy_chain expected cells cursor:
 J.cells_from expected cells cursor ->cells_from_pending expected cells cursor [::].
Proof.
 elim:cells expected=>[|c rest IH]expected /=.
 - by left.
 - move=>[Head Tail]. split;first exact Head. exact(IH _ Tail).
Qed.
Print Assumptions observed_writeback_pc.
End IMPCJointInvariantV2.
