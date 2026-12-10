From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCExpectedCursorLedger IMFetchActivePendingHistory IMFetchRequestSourceList FetchRequestSourceChainMath FrontendDecoderOwnerLedger IMCFNoCaptureSpan IMWeakPCFrontier IMNoExceptionExecutionDomain.
From NutProof Require IMPCJointInvariantDraft.
From NutProof Require IMPCJointHeadInterface.
From NutProof Require IMPCJointInvariantV2 IMIdleOddAnchorSpan IMRedirectCursorStep IMPCJointSchema IMWait2RequestAnchorSpan IMExtraSixRequestFirstCF IMNoExceptionActualPoint IMIdleWaitingCursor.
From NutProof Require IMPCConcreteCausalLedger.
From NutProof Require IMPCGeneratedCausalLedger IMPCGeneratedRouteSound IMEffectiveSixWait2BirthSound.
Module IMPCActualCausalRoutes.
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

Module K:=IMPCJointSchema.IMPCJointSchema.
Module W:=IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.
Module Path:=IMWait2RequestAnchorSpan.IMWait2RequestAnchorSpan.
Module Cancel:=IMFetchActivePendingStep.IMFetchActivePendingStep.
Module Debt:=IMPCConcreteCausalLedger.IMPCConcreteCausalLedger.
Module Gen:=IMPCGeneratedCausalLedger.IMPCGeneratedCausalLedger.
Module Front:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Inductive route choices initial whole(parent first:P.point choices):bits->bits->seq J.raw_cause->Prop:=
| legacy:forall e a cs,Gen.route choices initial whole parent first e a cs ->route choices initial whole parent first e a cs
| effective_six:forall producer waitingfirst producer_records records extra,
 S.execution choices initial whole producer producer_records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole producer waitingfirst ->
 Store.acc 51294%num(Debt.point_store choices producer)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(Debt.point_store choices producer)=from_nat 3 6 ->
 Store.acc 51324%num(Debt.point_store choices producer)=[::false] ->
 Store.acc 46570%num(Debt.point_store choices producer)=[::true] ->
 Store.acc 46488%num(Debt.point_store choices producer)=[::false] ->
 is_zero(Store.acc 46571%num(Debt.point_store choices producer))=true ->
 IBFWaitingPCRHold.IBFWaitingPCRHold.span choices initial whole waitingfirst parent ->S.execution choices initial whole parent records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 F.capturing(Debt.point_store choices parent) ->Store.acc 51294%num(Debt.point_store choices parent)=from_nat 2 2 ->
 route choices initial whole parent first(Debt.plus4(Debt.point_store choices parent))
 (cat(from_nat 3 2)(extract 38 3(Store.acc 46566%num(Debt.point_store choices parent))))
 [::J.Wait2Upper(P.cycle choices producer)(Debt.point_store choices producer)(P.cycle choices parent)(Debt.point_store choices parent)]
| nonbru_prediction_reverse:forall records,
 S.execution choices initial whole parent records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 F.capturing(Debt.point_store choices parent) ->E.is_bru(Store.acc 51300%num(Debt.point_store choices parent))=false ->
 route choices initial whole parent first(low 39(Store.acc 51298%num(Debt.point_store choices parent)))
 (Debt.plus4(Debt.point_store choices parent))[::J.FinishPrediction(P.cycle choices parent)(Debt.point_store choices parent)]
| compose:forall e m a left right,
 route choices initial whole parent first e m left ->route choices initial whole parent first m a right ->
 route choices initial whole parent first e a(left++right).
Definition pending choices initial whole current expected cursor cause:Prop:=
 exists parent first source_expected source_cursor causes,
 route choices initial whole parent first source_expected source_cursor causes /\
 Debt.safe_span choices initial whole first current /\List.In cause causes /\
 low 39 expected=low 39 source_expected /\low 39 cursor=low 39 source_cursor.
Definition cell_fact choices initial whole expected(c:J.cell)cause:Prop:=
 exists parent first child records source_expected source_cursor causes,
 route choices initial whole parent first source_expected source_cursor causes /\Debt.safe_span choices initial whole first child /\
 S.execution choices initial whole child records /\F.capturing(Debt.point_store choices child) /\
 J.capture_id c = P.cycle choices child /\J.capture_store c=Debt.point_store choices child /\
 List.In cause causes /\low 39 expected=low 39 source_expected /\J.cell_pc c=low 39 source_cursor.
Theorem route_sound choices initial whole parent first expected cursor causes:
 Front.domain choices initial whole ->route choices initial whole parent first expected cursor causes ->
 (forall cause,List.In cause causes ->J.raw_compatibility cause) ->low 39 expected=low 39 cursor.
Proof.
 move=>Domain Route. induction Route as[e a cs Old|producer waitingfirst producer_records records extra Producer Enter State Offset Ordinary Input Mask Reset Span Run Link Capture Waiting|records Run Link Capture NonBRU|e m a left right Left IHLeft Right IHRight];move=>Compatible.
 - exact(IMPCGeneratedRouteSound.IMPCGeneratedRouteSound.route_sound choices initial whole parent first e a cs Domain Old Compatible).
 - exact(IMEffectiveSixWait2BirthSound.IMEffectiveSixWait2BirthSound.actual_compatible choices initial whole producer waitingfirst parent records extra Enter State Offset Ordinary Input Mask Reset Span Run Domain Capture Waiting(Compatible _ (or_introl Logic.eq_refl))).
 - have Equal:=Compatible _ (or_introl Logic.eq_refl).
   unfold Debt.plus4. rewrite !(low_low _(leqnn 39)). exact Equal.
 - apply Logic.eq_trans with(low 39 m).
   + apply IHLeft. move=>c Member. apply Compatible. apply List.in_or_app. exact(or_introl Member).
   + apply IHRight. move=>c Member. apply Compatible. apply List.in_or_app. exact(or_intror Member).
Qed.
Inductive blocked choices initial whole(current:P.point choices)(expected cursor:bits):Prop:=
| actual_odd:forall reset_sample cache relay q seed pending0 anchor,
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 Front.domain choices initial whole ->H.history choices initial whole current cache relay q seed pending0 ->
 J.cursor_realized choices current q pending0(J.AwaitInput anchor) ->lsb anchor=true ->
 low 39 cursor=low 39 anchor ->blocked choices initial whole current expected cursor.
Theorem blocked_no_capture choices initial whole current records expected cursor:
 blocked choices initial whole current expected cursor ->S.execution choices initial whole current records ->~F.capturing(Debt.point_store choices current).
Proof.
 move=>[reset_sample cache relay q seed pending0 anchor Init Domain Trace Realized Odd Cursor]Run.
 exact(IMIdleOddAnchorSpan.IMIdleOddAnchorSpan.no_capture choices reset_sample initial whole current records cache relay q seed pending0 anchor Init Domain Run Trace Realized Odd).
Qed.
Theorem blocked_transport choices initial whole before after expected cursor:
 blocked choices initial whole before expected cursor ->W.quiet choices initial whole before after ->blocked choices initial whole after expected cursor.
Proof.
 move=>[reset_sample cache relay q seed pending0 anchor Init Domain Trace Realized Odd Cursor]Quiet.
 have[c1[r1[q1[p1[Trace1 Realized1]]]]]:=IMIdleOddAnchorSpan.IMIdleOddAnchorSpan.preserve choices reset_sample initial whole before after anchor Init Domain Quiet Odd cache relay q seed pending0 Trace Realized.
 exact(actual_odd choices initial whole after expected cursor reset_sample c1 r1 q1 seed p1 anchor Init Domain Trace1 Realized1 Odd Cursor).
Qed.
Definition instance choices initial whole(current:P.point choices):K.provenance:=
 {|K.cell_origin:=fun c cause=>exists expected,cell_fact choices initial whole expected c cause;
 K.cell_explains:=cell_fact choices initial whole;
 K.pending_origin:=fun cause=>exists expected cursor,pending choices initial whole current expected cursor cause;
 K.tail_explains:=pending choices initial whole current;
 K.blocked_tail:=blocked choices initial whole current|}.
Theorem pending_transport choices initial whole before after expected cursor cause:
 pending choices initial whole before expected cursor cause ->Debt.safe_span choices initial whole before after ->
 pending choices initial whole after expected cursor cause.
Proof.
 move=>[parent[first[e[a[causes[Route[Quiet[Member[Expected Cursor]]]]]]]]]Path0.
 exists parent,first,e,a,causes. split;first exact Route. split.
 - exact(Debt.safe_trans choices initial whole first before after Quiet Path0).
 - exact(conj Member(conj Expected Cursor)).
Qed.
Theorem capture_transfer choices initial whole child records expected cursor cause stage causes:
 pending choices initial whole child expected cursor cause ->S.execution choices initial whole child records ->
 F.capturing(Debt.point_store choices child) ->low 39(Store.acc 51299%num(Debt.point_store choices child))=low 39 cursor ->
 cell_fact choices initial whole expected(J.CFCell(P.cycle choices child)(Debt.point_store choices child)stage causes)cause.
Proof.
 move=>[parent[first[e[a[routecauses[Route[Quiet[Member[Expected Cursor]]]]]]]]]Run Capture PC.
 exists parent,first,child,records,e,a,routecauses.
 split;first exact Route. split;first exact Quiet. split;first exact Run. split;first exact Capture.
 split;first reflexivity. split;first reflexivity. split;first exact Member. split;first exact Expected.
 change(low 39(Store.acc 51299%num(Debt.point_store choices child))=low 39 a). by rewrite PC Cursor.
Qed.
Theorem route_sources choices initial whole parent first expected cursor causes:
 route choices initial whole parent first expected cursor causes ->forall cause,List.In cause causes ->J.raw_sources choices initial whole cause.
Proof.
 move=>Route. induction Route as[e a cs Old|producer waitingfirst producer_records records extra Producer Enter State Offset Ordinary Input Mask Reset Span Run Link Capture Waiting|records Run Link Capture NonBRU|e m a left right Left IHLeft Right IHRight];move=>c Member.
 - exact(Gen.route_sources choices initial whole parent first e a cs Old c Member).
 - destruct Member as[Same|Empty];last contradiction. subst c. split.
   + exact(IMNoExceptionActualPoint.IMNoExceptionActualPoint.reached choices initial whole producer producer_records Producer).
   + exact(IMNoExceptionActualPoint.IMNoExceptionActualPoint.reached choices initial whole parent records Run).
 - destruct Member as[Same|Empty];last contradiction. subst c.
   exact(IMNoExceptionActualPoint.IMNoExceptionActualPoint.reached choices initial whole parent records Run).
 - apply List.in_app_or in Member as[Member|Member];[exact(IHLeft c Member)|exact(IHRight c Member)].
Qed.
Theorem redirect_blocked choices initial whole current expected cursor:
 Debt.odd_redirect_tail choices initial whole current expected cursor ->blocked choices initial whole current expected cursor.
Proof.
 move=>[reset_sample producer first records cache relay q seed pending0 owner receipt Init Domain Run Trace Link Reset Redirect Retire Receipt Expected Cursor Odd Quiet].
 have[c1[r1[q1[FirstTrace[Empty[PC FirstCursor]]]]]]:=IMRedirectCursorStep.IMRedirectCursorStep.actual_step choices reset_sample initial whole producer first records cache relay q seed pending0 Init Domain Run Trace Link Reset Redirect.
 have[c2[r2[q2[p2[CurrentTrace CurrentCursor]]]]]:=IMIdleOddAnchorSpan.IMIdleOddAnchorSpan.preserve choices reset_sample initial whole first current _ Init Domain Quiet Odd c1 r1 q1 seed None FirstTrace FirstCursor.
 eapply actual_odd;try eassumption.
 rewrite(low_low _(leqnn 39)). exact Cursor.
Qed.
Print Assumptions route_sound.
Print Assumptions blocked_no_capture.
End IMPCActualCausalRoutes.
