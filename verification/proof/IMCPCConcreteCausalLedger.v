From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCExpectedCursorLedger IMCFetchActivePendingHistory IMCFetchRequestSourceList FetchRequestSourceChainMath FrontendDecoderOwnerLedger IMWeakPCFrontier IMCNoExceptionExecutionDomain.
From NutProof Require IMCPCJointInvariantDraft.
From NutProof Require IMCPCJointHeadInterface.
From NutProof Require IMCPCJointInvariantV2 IMCIdleOddAnchorSpan IMCRedirectCursorStep IMCPCJointSchema IMCWait2RequestAnchorSpan IMCPCFetchSourceFields IMCNoExceptionActualPoint IMCIdleWaitingCursor.
Module IMCPCConcreteCausalLedger.
Import IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.

Definition point_store choices(p:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Store.t:=ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices p).
Definition plus4(store:Store.t):bits:=low 39(LoFirrtl.addB_ext(Store.acc 51299%num store)(from_nat 3 4)).
Definition sequential_pc(store:Store.t):bits:=low 39(LoFirrtl.addB_ext(Store.acc 51299%num store)(IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.instruction_increment(Store.acc 51300%num store))).
Definition finish_shape(store:Store.t):Prop:=
 (Store.acc 51294%num store=from_nat 2 0 \/Store.acc 51294%num store=from_nat 2 1) /\
 (Store.acc 51406%num store=from_nat 3 0 \/Store.acc 51406%num store=from_nat 3 4 \/
 (Store.acc 51406%num store=from_nat 3 2 /\nth false(Store.acc 46500%num store)1=true)).
Definition force_shape(store:Store.t):Prop:=
 Store.acc 51324%num store=[::false] /\
 (Store.acc 51294%num store=from_nat 2 0 \/Store.acc 51294%num store=from_nat 2 1) /\
 Store.acc 51406%num store=from_nat 3 2 /\nth false(Store.acc 46500%num store)1=false /\
 (extract 2 0(Store.acc 46564%num store)==from_nat 3 4)=true.
Definition sequential_six(store:Store.t):Prop:=
 Store.acc 51294%num store=from_nat 2 1 /\Store.acc 51292%num store=from_nat 3 6 /\
 Store.acc 51324%num store=[::false] /\Store.acc 46570%num store=[::true] /\
 nth false(Store.acc 46500%num store)3=true /\
 Store.acc 46399%num store=[::false] /\Store.acc 46316%num store=[::false].
(* No capture and no cancellation may be crossed. Every edge is an actual
   same-run edge; this relation is not a numerical ordering of source ids. *)
Inductive safe_span choices initial whole:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices->EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices->Prop:=
| safe_here:forall current,safe_span choices initial whole current current
| safe_step:forall first before after records,
 safe_span choices initial whole first before ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 ~IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(point_store choices before) ->IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(point_store choices before)=false ->
 safe_span choices initial whole first after.
Lemma safe_trans choices initial whole first middle current:
 safe_span choices initial whole first middle ->safe_span choices initial whole middle current ->
 safe_span choices initial whole first current.
Proof.
 move=>Prefix Path0. induction Path0 as[current|start before after records Path0 IH Run Link NoCapture Clear].
 - exact Prefix.
 - exact(safe_step choices initial whole first before after records(IH Prefix)Run Link NoCapture Clear).
Qed.
Lemma waiting_safe choices initial whole first current:
 IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.quiet choices initial whole first current ->safe_span choices initial whole first current.
Proof.
 move=>Quiet. induction Quiet as[current|first before after records Quiet IH Run Link Eval Reset Flush NoCapture].
 - exact(safe_here choices initial whole current).
 - apply(safe_step choices initial whole first before after records IH Run Link).
   + move=>[_[_ Capture]]. by rewrite NoCapture in Capture.
   + exact(IMCPCFetchSourceFields.IMCPCFetchSourceFields.clear_cancel choices before Reset Flush).
Qed.
(* The four constructors fix the causal endpoints from concrete DUT fields.
   Finish is only a non-BRU sequential retirement discrepancy. Force and
   Wait2 use their precise physical producer/resume guards. *)
Inductive birth choices initial whole:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices->EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices->bits->bits->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_cause->Prop:=
| finish_birth:forall parent first records,
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole parent records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(point_store choices parent) ->finish_shape(point_store choices parent) ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num(point_store choices parent))=false ->
 birth choices initial whole parent first(sequential_pc(point_store choices parent))(low 39(Store.acc 51298%num(point_store choices parent)))
 (IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.FinishPrediction(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(point_store choices parent))
| force_birth:forall parent first records,
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole parent records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(point_store choices parent) ->force_shape(point_store choices parent) ->
 birth choices initial whole parent first(plus4(point_store choices parent))
 (low 39(IMCPCFetchSourceFields.IMCPCFetchSourceFields.crossing_pc choices parent))
 (IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.ForceUpper(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(point_store choices parent))
| wait2_birth:forall producer waitingfirst parent first producer_records records,
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole producer producer_records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole producer waitingfirst ->
 sequential_six(point_store choices producer) ->IMCWait2RequestAnchorSpan.IMCWait2RequestAnchorSpan.span choices initial whole waitingfirst parent ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole parent records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(point_store choices parent) ->Store.acc 51294%num(point_store choices parent)=from_nat 2 2 ->
 birth choices initial whole parent first(plus4(point_store choices parent))
 (cat(from_nat 3 2)(extract 38 3(Store.acc 46566%num(point_store choices parent))))
 (IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Wait2Upper(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices producer)(point_store choices producer)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(point_store choices parent))
| wait3_birth:forall parent first records,
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole parent records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(point_store choices parent) ->Store.acc 51294%num(point_store choices parent)=from_nat 2 3 ->
 birth choices initial whole parent first(low 39(Store.acc 51298%num(point_store choices parent)))
 (low 39(Store.acc 46564%num(point_store choices parent)))
 (IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Wait3Handoff(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(point_store choices parent)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(point_store choices parent)).
Definition pending choices initial whole current expected cursor cause:Prop:=
 exists parent first source_expected source_cursor,
 birth choices initial whole parent first source_expected source_cursor cause /\safe_span choices initial whole first current /\
 low 39 expected=low 39 source_expected /\low 39 cursor=low 39 source_cursor.
Definition cell_fact choices initial whole expected(c:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell)cause:Prop:=
 exists parent first child records source_expected source_cursor,
 birth choices initial whole parent first source_expected source_cursor cause /\safe_span choices initial whole first child /\
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole child records /\IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(point_store choices child) /\
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c = EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices child /\IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store c=point_store choices child /\
 low 39 expected=low 39 source_expected /\IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc c=low 39 source_cursor.
Definition cell_origin choices initial whole c cause:Prop:=exists expected,cell_fact choices initial whole expected c cause.
(* A redirect epoch is bound to the actual retiring WB receipt. No equality
   between its normalized successor and the raw target is required. *)
Inductive odd_redirect_tail choices initial whole(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)(expected cursor:bits):Prop:=
| odd_redirect:forall reset_sample before first records cache relay q seed pending0 owner receipt,
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole before cache relay q seed pending0 ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before first ->
 is_zero(Store.acc 46594%num(point_store choices before))=true ->
 Store.acc 46584%num(point_store choices before)=[::true] ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=Some owner ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt ->
 low 39 expected=low 39(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt) ->
 low 39 cursor=low 39(Store.acc 46586%num(point_store choices before)) ->
 lsb(low 39(Store.acc 46586%num(point_store choices before)))=true ->
 IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.quiet choices initial whole first current ->odd_redirect_tail choices initial whole current expected cursor.
Theorem odd_redirect_transport choices initial whole before after expected cursor:
 odd_redirect_tail choices initial whole before expected cursor ->IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.quiet choices initial whole before after ->
 odd_redirect_tail choices initial whole after expected cursor.
Proof.
 move=>Blocked Path0. destruct Blocked as[reset_sample producer first records cache relay q seed pending0 owner receipt Init Domain Run Trace Link Reset Redirect Retire Receipt Expected Cursor Odd Quiet].
 eapply odd_redirect;try eassumption.
 exact(IMCPCJointInvariantV2.IMCPCJointInvariantV2.quiet_trans choices initial whole first before after Quiet Path0).
Qed.
Theorem odd_redirect_no_capture choices initial whole current records expected cursor:
 odd_redirect_tail choices initial whole current expected cursor ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 ~IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(point_store choices current).
Proof.
 move=>Blocked CurrentRun. destruct Blocked as[reset_sample producer first producer_records cache relay q seed pending0 owner receipt Init Domain Run Trace Link Reset Redirect Retire Receipt Expected Cursor Odd Quiet].
 have[c1[r1[q1[FirstTrace[Empty[PC FirstCursor]]]]]]:=IMCRedirectCursorStep.IMCRedirectCursorStep.actual_step choices reset_sample initial whole producer first producer_records cache relay q seed pending0 Init Domain Run Trace Link Reset Redirect.
 have[c2[r2[q2[p2[CurrentTrace CurrentCursor]]]]]:=IMCIdleOddAnchorSpan.IMCIdleOddAnchorSpan.preserve choices reset_sample initial whole first current _ Init Domain Quiet Odd c1 r1 q1 seed None FirstTrace FirstCursor.
 exact(IMCIdleOddAnchorSpan.IMCIdleOddAnchorSpan.no_capture choices reset_sample initial whole current records c2 r2 q2 seed p2 _ Init Domain CurrentRun CurrentTrace CurrentCursor Odd).
Qed.
Definition instance choices initial whole(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):IMCPCJointSchema.IMCPCJointSchema.provenance:=
 {|IMCPCJointSchema.IMCPCJointSchema.cell_origin:=cell_origin choices initial whole;
 IMCPCJointSchema.IMCPCJointSchema.cell_explains:=cell_fact choices initial whole;
 IMCPCJointSchema.IMCPCJointSchema.pending_origin:=fun cause=>exists expected cursor,pending choices initial whole current expected cursor cause;
 IMCPCJointSchema.IMCPCJointSchema.tail_explains:=pending choices initial whole current;
 IMCPCJointSchema.IMCPCJointSchema.blocked_tail:=odd_redirect_tail choices initial whole current|}.
Definition joint choices initial whole current:=IMCPCJointSchema.IMCPCJointSchema.joint choices initial whole current(instance choices initial whole current).
Theorem birth_sources choices initial whole parent first expected cursor cause:
 birth choices initial whole parent first expected cursor cause ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_sources choices initial whole cause.
Proof.
 move=>Born. destruct Born as[parent first records Run Link Capture Shape NonBRU|
 parent first records Run Link Capture Shape|
 producer waitingfirst parent first producer_records records ProducerRun Enter Shape Span Run Link Capture State|
 parent first records Run Link Capture State].
 - exact(IMCNoExceptionActualPoint.IMCNoExceptionActualPoint.reached choices initial whole parent records Run).
 - exact(IMCNoExceptionActualPoint.IMCNoExceptionActualPoint.reached choices initial whole parent records Run).
 - split.
   + exact(IMCNoExceptionActualPoint.IMCNoExceptionActualPoint.reached choices initial whole producer producer_records ProducerRun).
   + exact(IMCNoExceptionActualPoint.IMCNoExceptionActualPoint.reached choices initial whole parent records Run).
 - have Reached:=IMCNoExceptionActualPoint.IMCNoExceptionActualPoint.reached choices initial whole parent records Run.
   exact(conj Reached Reached).
Qed.
Theorem pending_transport choices initial whole before after expected cursor cause:
 pending choices initial whole before expected cursor cause ->safe_span choices initial whole before after ->
 pending choices initial whole after expected cursor cause.
Proof.
 move=>[parent[first[e[a[Born[Quiet[Expected Cursor]]]]]]]Path0.
 exists parent,first,e,a. split;first exact Born. split;last exact(conj Expected Cursor).
 exact(safe_trans choices initial whole first before after Quiet Path0).
Qed.
Theorem capture_transfer choices initial whole child records expected cursor cause stage causes:
 pending choices initial whole child expected cursor cause ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole child records ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(point_store choices child) ->low 39(Store.acc 51299%num(point_store choices child))=low 39 cursor ->
 cell_fact choices initial whole expected(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.CFCell(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices child)(point_store choices child)stage causes)cause.
Proof.
 move=>[parent[first[e[a[Born[Quiet[Expected Cursor]]]]]]]Run Capture PC.
 exists parent,first,child,records,e,a.
 split;first exact Born. split;first exact Quiet. split;first exact Run. split;first exact Capture.
 split;first reflexivity. split;first reflexivity. split;first exact Expected.
 change(low 39(Store.acc 51299%num(point_store choices child))=low 39 a). by rewrite PC Cursor.
Qed.
Theorem cell_transport choices initial whole expected c cause stage causes:
 cell_fact choices initial whole expected c cause ->
 cell_fact choices initial whole expected(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.CFCell(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c)(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store c)stage causes)cause.
Proof. exact(fun Fact=>Fact). Qed.
End IMCPCConcreteCausalLedger.
