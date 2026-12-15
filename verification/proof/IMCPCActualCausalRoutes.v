From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCExpectedCursorLedger IMCFetchActivePendingHistory IMCFetchRequestSourceList FetchRequestSourceChainMath FrontendDecoderOwnerLedger IMWeakPCFrontier IMCNoExceptionExecutionDomain.
From NutProof Require IMCPCJointInvariantDraft.
From NutProof Require IMCPCJointHeadInterface.
From NutProof Require IMCPCJointInvariantV2 IMCIdleOddAnchorSpan IMCRedirectCursorStep IMCPCJointSchema IMCWait2RequestAnchorSpan IMCExtraSixRequestFirstCF IMCNoExceptionActualPoint IMCIdleWaitingCursor.
From NutProof Require IMCPCConcreteCausalLedger.
From NutProof Require IMCPCGeneratedCausalLedger IMCPCGeneratedRouteSound IMCEffectiveSixWait2BirthSound.
Module IMCPCActualCausalRoutes.
Import IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.

Inductive route choices initial whole(parent first:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):bits->bits->seq IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_cause->Prop:=
| legacy:forall e a cs,IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.route choices initial whole parent first e a cs ->route choices initial whole parent first e a cs
| effective_six:forall producer waitingfirst producer_records records extra,
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole producer producer_records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole producer waitingfirst ->
 Store.acc 51294%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices producer)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices producer)=from_nat 3 6 ->
 Store.acc 51324%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices producer)=[::false] ->
 Store.acc 46570%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices producer)=[::true] ->
 Store.acc 46488%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices producer)=[::false] ->
 is_zero(Store.acc 46571%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices producer))=true ->
 IBFWaitingPCRHold.IBFWaitingPCRHold.span choices initial whole waitingfirst parent ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole parent records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent) ->Store.acc 51294%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)=from_nat 2 2 ->
 route choices initial whole parent first(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.plus4(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))
 (cat(from_nat 3 2)(extract 38 3(Store.acc 46566%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))))
 [::IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Wait2Upper(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices producer)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices producer)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)]
| nonbru_prediction_reverse:forall records,
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole parent records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent) ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))=false ->
 route choices initial whole parent first(low 39(Store.acc 51298%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)))
 (IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.sequential_pc(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))[::IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.FinishPrediction(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)]
| compose:forall e m a left right,
 route choices initial whole parent first e m left ->route choices initial whole parent first m a right ->
 route choices initial whole parent first e a(left++right).
Definition pending choices initial whole current expected cursor cause:Prop:=
 exists parent first source_expected source_cursor causes,
 route choices initial whole parent first source_expected source_cursor causes /\
 IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_span choices initial whole first current /\List.In cause causes /\
 low 39 expected=low 39 source_expected /\low 39 cursor=low 39 source_cursor.
Definition cell_fact choices initial whole expected(c:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell)cause:Prop:=
 exists parent first child records source_expected source_cursor causes,
 route choices initial whole parent first source_expected source_cursor causes /\IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_span choices initial whole first child /\
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole child records /\IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices child) /\
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c = EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices child /\IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store c=IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices child /\
 List.In cause causes /\low 39 expected=low 39 source_expected /\IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc c=low 39 source_cursor.
Theorem route_sound choices initial whole parent first expected cursor causes:
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->route choices initial whole parent first expected cursor causes ->
 (forall cause,List.In cause causes ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_compatibility cause) ->low 39 expected=low 39 cursor.
Proof.
 move=>Domain Route. induction Route as[e a cs Old|producer waitingfirst producer_records records extra Producer Enter State Offset Ordinary Input Mask Reset Span Run Link Capture Waiting|records Run Link Capture NonBRU|e m a left right Left IHLeft Right IHRight];move=>Compatible.
 - exact(IMCPCGeneratedRouteSound.IMCPCGeneratedRouteSound.route_sound choices initial whole parent first e a cs Domain Old Compatible).
 - exact(IMCEffectiveSixWait2BirthSound.IMCEffectiveSixWait2BirthSound.actual_compatible choices initial whole producer waitingfirst parent records extra Enter State Offset Ordinary Input Mask Reset Span Run Capture Waiting(Compatible _ (or_introl Logic.eq_refl))).
 - have Equal:=Compatible _ (or_introl Logic.eq_refl).
   unfold IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.sequential_pc. rewrite !(low_low _(leqnn 39)). exact Equal.
 - apply Logic.eq_trans with(low 39 m).
   + apply IHLeft. move=>c Member. apply Compatible. apply List.in_or_app. exact(or_introl Member).
   + apply IHRight. move=>c Member. apply Compatible. apply List.in_or_app. exact(or_intror Member).
Qed.
Inductive blocked choices initial whole(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)(expected cursor:bits):Prop:=
| actual_odd:forall reset_sample cache relay q seed pending0 anchor,
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole current cache relay q seed pending0 ->
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices current q pending0(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.AwaitInput anchor) ->lsb anchor=true ->
 low 39 cursor=low 39 anchor ->blocked choices initial whole current expected cursor.
Theorem blocked_no_capture choices initial whole current records expected cursor:
 blocked choices initial whole current expected cursor ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->~IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices current).
Proof.
 move=>[reset_sample cache relay q seed pending0 anchor Init Domain Trace Realized Odd Cursor]Run.
 exact(IMCIdleOddAnchorSpan.IMCIdleOddAnchorSpan.no_capture choices reset_sample initial whole current records cache relay q seed pending0 anchor Init Domain Run Trace Realized Odd).
Qed.
Theorem blocked_transport choices initial whole before after expected cursor:
 blocked choices initial whole before expected cursor ->IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.quiet choices initial whole before after ->blocked choices initial whole after expected cursor.
Proof.
 move=>[reset_sample cache relay q seed pending0 anchor Init Domain Trace Realized Odd Cursor]Quiet.
 have[c1[r1[q1[p1[Trace1 Realized1]]]]]:=IMCIdleOddAnchorSpan.IMCIdleOddAnchorSpan.preserve choices reset_sample initial whole before after anchor Init Domain Quiet Odd cache relay q seed pending0 Trace Realized.
 exact(actual_odd choices initial whole after expected cursor reset_sample c1 r1 q1 seed p1 anchor Init Domain Trace1 Realized1 Odd Cursor).
Qed.
Definition instance choices initial whole(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):IMCPCJointSchema.IMCPCJointSchema.provenance:=
 {|IMCPCJointSchema.IMCPCJointSchema.cell_origin:=fun c cause=>exists expected,cell_fact choices initial whole expected c cause;
 IMCPCJointSchema.IMCPCJointSchema.cell_explains:=cell_fact choices initial whole;
 IMCPCJointSchema.IMCPCJointSchema.pending_origin:=fun cause=>exists expected cursor,pending choices initial whole current expected cursor cause;
 IMCPCJointSchema.IMCPCJointSchema.tail_explains:=pending choices initial whole current;
 IMCPCJointSchema.IMCPCJointSchema.blocked_tail:=blocked choices initial whole current|}.
Theorem pending_transport choices initial whole before after expected cursor cause:
 pending choices initial whole before expected cursor cause ->IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_span choices initial whole before after ->
 pending choices initial whole after expected cursor cause.
Proof.
 move=>[parent[first[e[a[causes[Route[Quiet[Member[Expected Cursor]]]]]]]]]Path0.
 exists parent,first,e,a,causes. split;first exact Route. split.
 - exact(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_trans choices initial whole first before after Quiet Path0).
 - exact(conj Member(conj Expected Cursor)).
Qed.
Theorem capture_transfer choices initial whole child records expected cursor cause stage causes:
 pending choices initial whole child expected cursor cause ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole child records ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices child) ->low 39(Store.acc 51299%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices child))=low 39 cursor ->
 cell_fact choices initial whole expected(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.CFCell(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices child)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices child)stage causes)cause.
Proof.
 move=>[parent[first[e[a[routecauses[Route[Quiet[Member[Expected Cursor]]]]]]]]]Run Capture PC.
 exists parent,first,child,records,e,a,routecauses.
 split;first exact Route. split;first exact Quiet. split;first exact Run. split;first exact Capture.
 split;first reflexivity. split;first reflexivity. split;first exact Member. split;first exact Expected.
 change(low 39(Store.acc 51299%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices child))=low 39 a). by rewrite PC Cursor.
Qed.
Theorem route_sources choices initial whole parent first expected cursor causes:
 route choices initial whole parent first expected cursor causes ->forall cause,List.In cause causes ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_sources choices initial whole cause.
Proof.
 move=>Route. induction Route as[e a cs Old|producer waitingfirst producer_records records extra Producer Enter State Offset Ordinary Input Mask Reset Span Run Link Capture Waiting|records Run Link Capture NonBRU|e m a left right Left IHLeft Right IHRight];move=>c Member.
 - exact(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.route_sources choices initial whole parent first e a cs Old c Member).
 - destruct Member as[Same|Empty];last contradiction. subst c. split.
   + exact(IMCNoExceptionActualPoint.IMCNoExceptionActualPoint.reached choices initial whole producer producer_records Producer).
   + exact(IMCNoExceptionActualPoint.IMCNoExceptionActualPoint.reached choices initial whole parent records Run).
 - destruct Member as[Same|Empty];last contradiction. subst c.
   exact(IMCNoExceptionActualPoint.IMCNoExceptionActualPoint.reached choices initial whole parent records Run).
 - apply List.in_app_or in Member as[Member|Member];[exact(IHLeft c Member)|exact(IHRight c Member)].
Qed.
Theorem redirect_blocked choices initial whole current expected cursor:
 IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.odd_redirect_tail choices initial whole current expected cursor ->blocked choices initial whole current expected cursor.
Proof.
 move=>[reset_sample producer first records cache relay q seed pending0 owner receipt Init Domain Run Trace Link Reset Redirect Retire Receipt Expected Cursor Odd Quiet].
 have[c1[r1[q1[FirstTrace[Empty[PC FirstCursor]]]]]]:=IMCRedirectCursorStep.IMCRedirectCursorStep.actual_step choices reset_sample initial whole producer first records cache relay q seed pending0 Init Domain Run Trace Link Reset Redirect.
 have[c2[r2[q2[p2[CurrentTrace CurrentCursor]]]]]:=IMCIdleOddAnchorSpan.IMCIdleOddAnchorSpan.preserve choices reset_sample initial whole first current _ Init Domain Quiet Odd c1 r1 q1 seed None FirstTrace FirstCursor.
 eapply actual_odd;try eassumption.
 rewrite(low_low _(leqnn 39)). exact Cursor.
Qed.
End IMCPCActualCausalRoutes.
