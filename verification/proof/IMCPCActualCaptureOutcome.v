From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCExpectedCursorLedger IMCFetchActivePendingHistory IMCFetchRequestSourceList FetchRequestSourceChainMath FrontendDecoderOwnerLedger IMCNoCaptureSpan IMWeakPCFrontier IMCNoExceptionExecutionDomain.
From NutProof Require IMCPCJointInvariantDraft.
From NutProof Require IMCPCJointHeadInterface.
From NutProof Require IMCPCJointInvariantV2 IMCIdleOddAnchorSpan IMCRedirectCursorStep IMCPCJointSchema IMCWait2RequestAnchorSpan IMCExtraSixRequestFirstCF IMCNoExceptionActualPoint IMCIdleWaitingCursor.
From NutProof Require IMCPCConcreteCausalLedger.
From NutProof Require IMCPCGeneratedCausalLedger IMCPCGeneratedRouteSound IMCEffectiveSixWait2BirthSound.
From NutProof Require IMCPCActualCausalRoutes.
From NutProof Require IMCPCActualSuccessorLedger IMCPCWait2ExitPlan IMCPCActualWait2Birth IMCPCWait2SavedExistence IMCWait2CursorStep IMCFetchNextInputSpan.
From NutProof Require IMCWait3CursorStep IMCPCGeneratedWait3Birth IMCPCActualLedgerLift IMCPCActualCaptureExitPlans.
From NutProof Require IMCPCCompressedFinishCursor IMCPCCompressedRetainedCursor.
From NutProof Require IMCNormalFinishCursorStep IMCOffsetTwoBranchFinishCursorStep.
From NutProof Require IMCPCForceConcreteCursorStep IMCPCForceExitPlan IMCPCForceSequentialPrediction.
Module IMCPCActualCaptureOutcome.

Import NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.


























Definition plain_cursor(claim:NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_claim):Prop:=match claim with NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.OddBlocked _ _=>False|_=>True end.
Definition born choices(before:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)(ledger:NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.ledger):=NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.saved_source ledger).
Definition outcome choices initial whole(before after:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)ledger seed:Prop:=
 exists cache relay q pending claim,plain_cursor claim /\
 NutProof.IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole after cache relay q seed pending /\NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices after q pending claim /\
 inhabited(NutProof.IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.exit_plan choices initial whole before after(NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim)(born choices before ledger)) /\
 NutProof.IMCPCJointSchema.IMCPCJointSchema.cells_from(NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.instance choices initial whole after)(low 39(Store.acc 51298%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)))[::](NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim)(born choices before ledger) /\
 (forall cause,List.In cause(born choices before ledger) ->exists expected,NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.pending choices initial whole after expected(NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim)cause).
Lemma waiting_chain choices current q pending claim:
 NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices current q pending claim ->Store.acc 51294%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices current)=from_nat 2 2 ->
 exists anchor,FetchRequestSourceChainMath.FetchRequestSourceChainMath.chain_from anchor
 (IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued choices current q++IMCFetchRequestSourceList.IMCFetchRequestSourceList.pending_sources pending)
 (IMCFetchQuietPCSuccessor.IMCFetchQuietPCSuccessor.pc choices current).
Proof.
 move=>Cursor State. destruct claim as[anchor|anchor offset|saved anchor jump|architectural raw];cbn[NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized]in Cursor.
 - destruct Cursor as[Mode Chain]. rewrite State in Mode. discriminate Mode.
 - destruct Cursor as[Mode[_ Chain]]. rewrite State in Mode. discriminate Mode.
 - destruct Cursor as[Mode[_ Chain]]. exists anchor. exact Chain.
 - destruct Cursor as[Mode Rest]. rewrite State in Mode. discriminate Mode.
Qed.
Theorem wait2 choices reset_sample initial whole before after records ledger cache relay q seed pending claim:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 NutProof.FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.history choices initial whole before ledger ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->NutProof.IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole before cache relay q seed pending ->
 NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices before q pending claim ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 NutProof.IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before) ->Store.acc 51294%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=from_nat 2 2 ->
 outcome choices initial whole before after ledger seed.
Proof.
 move=>Init Domain History Run Trace Cursor Link Capture State.
 have[anchor Chain]:=waiting_chain choices before q pending claim Cursor State.
 have[_[_[Input _]]]:=NutProof.IMCCaptureControlFacts.IMCCaptureControlFacts.actual_capture choices initial whole before records Run Capture.
 have Active:is_zero(Store.acc 46570%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=false by rewrite Input.
 have PC:=IMCFetchNextInputSpan.IMCFetchNextInputSpan.actual_input_pc choices reset_sample initial whole before cache relay q seed pending anchor Init Domain Trace Chain Active.
 have[c1[r1[q1[p1[After Realized]]]]]:=IMCWait2CursorStep.IMCWait2CursorStep.actual_step choices reset_sample initial whole before after records cache relay q seed pending anchor Init Domain Run Trace Chain Link Capture State.
 rewrite -PC in Realized.
 exists c1,r1,q1,p1,(NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.ExtraCursor(Store.acc 46566%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))(from_nat 3 2)).
 split;first exact I. split;first exact After. split;first exact Realized.
 split.
 - exact(IMCPCWait2ExitPlan.IMCPCWait2ExitPlan.actual_plan choices initial whole before after records ledger History Run Domain Link Capture State).
 - have[id[store Source]]:=IMCPCWait2SavedExistence.IMCPCWait2SavedExistence.actual_saved_exists choices initial whole before ledger History State.
   split.
   + exact(IMCPCActualWait2Birth.IMCPCActualWait2Birth.actual_tail choices initial whole before after records ledger id store History Source Run Domain Link Capture State).
   + exact(IMCPCActualWait2Birth.IMCPCActualWait2Birth.pending_complete choices initial whole before after records ledger id store History Source Run Link Capture State).
Qed.
Theorem wait3 choices reset_sample initial whole before after records ledger cache relay q seed pending:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 NutProof.FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.history choices initial whole before ledger ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->NutProof.IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole before cache relay q seed pending ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 NutProof.IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before) ->Store.acc 51294%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=from_nat 2 3 ->
 outcome choices initial whole before after ledger seed.
Proof.
 move=>Init Domain History Run Trace Link Capture State.
 have[c1[r1[q1[p1[After Realized]]]]]:=IMCWait3CursorStep.IMCWait3CursorStep.actual_step choices reset_sample initial whole before after records cache relay q seed pending Init Domain Run Trace Link Capture State.
 exists c1,r1,q1,p1,(NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.AwaitInput(Store.acc 46564%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))).
 split;first exact I. split;first exact After. split;first exact Realized. split.
 - constructor. exact(IMCPCActualCaptureExitPlans.IMCPCActualCaptureExitPlans.wait3_plan choices initial whole before after records ledger History Run Link Capture State).
 - split.
   + apply IMCPCActualLedgerLift.IMCPCActualLedgerLift.chain_lift.
     exact(IMCPCGeneratedWait3Birth.IMCPCGeneratedWait3Birth.actual_tail choices initial whole before after records(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.saved_source ledger)Run Domain Link Capture State).
   + move=>cause Member.
     have[expected Pending]:=IMCPCGeneratedWait3Birth.IMCPCGeneratedWait3Birth.pending_complete choices initial whole before after records(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.saved_source ledger)Run Link Capture State cause Member.
     exists expected. exact(IMCPCActualLedgerLift.IMCPCActualLedgerLift.pending_lift choices initial whole after expected _ cause Pending).
Qed.
Theorem normal choices reset_sample initial whole before after records ledger cache relay q seed pending extra upper:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 NutProof.FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.history choices initial whole before ledger ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->NutProof.IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole before cache relay q seed pending ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 NutProof.IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before) ->
 Store.acc 51294%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=from_nat 3(if upper then 4 else 0) ->
 Store.acc 51324%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=[::false] ->
 outcome choices initial whole before after ledger seed.
Proof.
 move=>Init Domain History Run Trace Link Capture State Offset Ordinary.
 have[c1[r1[q1[p1[After Realized]]]]]:=IMCNormalFinishCursorStep.IMCNormalFinishCursorStep.actual_step choices reset_sample initial whole before after records cache relay q seed pending extra upper Init Domain Run Trace Link Capture State Offset Ordinary.
 exists c1,r1,q1,p1,(NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.AwaitInput(Store.acc 51298%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))).
 split;first exact I. split;first exact After. split;first exact Realized. split.
 - constructor. exact(IMCPCActualCaptureExitPlans.IMCPCActualCaptureExitPlans.prediction_plan choices initial whole before after records ledger History Run Link Capture).
 - split;first by left.
   have Born:born choices before ledger=(if NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))then[::]else[::NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.FinishPrediction(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)]).
   { rewrite/born/NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born/NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.forceb Ordinary State Offset. destruct extra,upper;cbn;case:(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)));reflexivity. }
   rewrite Born. case NonBRU:(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))).
   { move=>cause Empty. contradiction. }
   move=>cause[Same|Empty];last contradiction. subst cause.
   exists(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.sequential_pc(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)).
   exists before,after,(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.sequential_pc(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)),(low 39(Store.acc 51298%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))),[::NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.FinishPrediction(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)].
   split;first exact(NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.legacy choices initial whole before after _ _ _(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.route_nonbru_prediction choices initial whole before after records Run Link Capture NonBRU)).
   split;first exact(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_here choices initial whole after). split;first by left. split;reflexivity.
Qed.
Theorem offset_two_branch choices reset_sample initial whole before after records ledger cache relay q seed pending extra:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 NutProof.FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.history choices initial whole before ledger ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->NutProof.IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole before cache relay q seed pending ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 NutProof.IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before) ->
 Store.acc 51294%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=from_nat 3 2 ->
 nth false(Store.acc 46500%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))1=true ->
 Store.acc 51324%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=[::false] ->
 outcome choices initial whole before after ledger seed.
Proof.
 move=>Init Domain History Run Trace Link Capture State Offset Branch Ordinary.
 have[c1[r1[q1[p1[After Realized]]]]]:=IMCOffsetTwoBranchFinishCursorStep.IMCOffsetTwoBranchFinishCursorStep.actual_step choices reset_sample initial whole before after records cache relay q seed pending extra Init Domain Run Trace Link Capture State Offset Branch Ordinary.
 exists c1,r1,q1,p1,(NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.AwaitInput(Store.acc 51298%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))).
 split;first exact I. split;first exact After. split;first exact Realized. split.
 - constructor. exact(IMCPCActualCaptureExitPlans.IMCPCActualCaptureExitPlans.prediction_plan choices initial whole before after records ledger History Run Link Capture).
 - split;first by left.
   have Born:born choices before ledger=(if NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))then[::]else[::NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.FinishPrediction(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)]).
   { rewrite/born/NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born/NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.forceb Ordinary State Offset Branch. destruct extra;cbn;case:(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)));reflexivity. }
   rewrite Born. case NonBRU:(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))).
   { move=>cause Empty. contradiction. }
   move=>cause[Same|Empty];last contradiction. subst cause.
   exists(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.sequential_pc(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)).
   exists before,after,(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.sequential_pc(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)),(low 39(Store.acc 51298%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))),[::NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.FinishPrediction(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)].
   split;first exact(NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.legacy choices initial whole before after _ _ _(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.route_nonbru_prediction choices initial whole before after records Run Link Capture NonBRU)).
   split;first exact(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_here choices initial whole after). split;first by left. split;reflexivity.
Qed.
Theorem compressed_finish choices reset_sample initial whole before after records ledger cache relay q seed pending extra upper middle:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 NutProof.FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.history choices initial whole before ledger ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->NutProof.IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole before cache relay q seed pending ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 NutProof.IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before) ->
 Store.acc 51294%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=from_nat 3(if middle then (if upper then 6 else 2) else (if upper then 4 else 0)) ->
 Store.acc 51324%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=[::true] ->
 (middle||nth false(Store.acc 46500%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))0)=true ->
 outcome choices initial whole before after ledger seed.
Proof.
 move=>Init Domain History Run Trace Link Capture State Offset Compressed Finish.
 have[c1[r1[q1[p1[After Realized]]]]]:=IMCPCCompressedFinishCursor.IMCPCCompressedFinishCursor.actual_step choices reset_sample initial whole before after records cache relay q seed pending extra upper middle Init Domain Run Trace Link Capture State Offset Compressed Finish.
 exists c1,r1,q1,p1,(NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.AwaitInput(Store.acc 51298%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))).
 split;first exact I. split;first exact After. split;first exact Realized. split.
 - constructor. exact(IMCPCActualCaptureExitPlans.IMCPCActualCaptureExitPlans.prediction_plan choices initial whole before after records ledger History Run Link Capture).
 - split;first by left.
   have Born:born choices before ledger=(if NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))then[::]else[::NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.FinishPrediction(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)]).
   { rewrite/born/NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born/NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.forceb Compressed State. destruct extra;cbn;case:(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)));reflexivity. }
   rewrite Born. case NonBRU:(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))).
   { move=>cause Empty. contradiction. }
   move=>cause[Same|Empty];last contradiction. subst cause.
   exists(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.sequential_pc(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)).
   exists before,after,(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.sequential_pc(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)),(low 39(Store.acc 51298%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))),[::NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.FinishPrediction(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)].
   split;first exact(NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.legacy choices initial whole before after _ _ _(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.route_nonbru_prediction choices initial whole before after records Run Link Capture NonBRU)).
   split;first exact(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_here choices initial whole after). split;first by left. split;reflexivity.
Qed.
Theorem compressed_retained choices reset_sample initial whole before after records ledger cache relay q seed pending extra upper:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 NutProof.FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.history choices initial whole before ledger ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->NutProof.IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole before cache relay q seed pending ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 NutProof.IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before) ->
 Store.acc 51294%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=from_nat 3(if upper then 4 else 0) ->
 Store.acc 51324%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=[::true] ->
 nth false(Store.acc 46500%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))0=false ->
 outcome choices initial whole before after ledger seed.
Proof.
 move=>Init Domain History Run Trace Link Capture State Offset Compressed Branch.
 have[c1[r1[q1[p1[After[Realized Prediction]]]]]]:=IMCPCCompressedRetainedCursor.IMCPCCompressedRetainedCursor.actual_step choices reset_sample initial whole before after records cache relay q seed pending extra upper Init Domain Run Trace Link Capture State Offset Branch Compressed.
 have Low:low 39(Store.acc 51298%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=Store.acc 51298%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before).
 { rewrite -Prediction. unfold IMCPCCompressedRetainedCursor.IMCPCCompressedRetainedCursor.claim,NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc.
   have Width:size(cat(low 3(from_nat 3(if upper then 6 else 2)))(extract 38 3(Store.acc 46566%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))))=39 by rewrite size_cat size_low size_extract.
   by rewrite -{1}Width low_size. }
 exists c1,r1,q1,p1,(IMCPCCompressedRetainedCursor.IMCPCCompressedRetainedCursor.claim choices before upper).
 split;first exact I. split;first exact After. split;first exact Realized. split.
 - rewrite Prediction -{1}Low. constructor. exact(IMCPCActualCaptureExitPlans.IMCPCActualCaptureExitPlans.prediction_plan choices initial whole before after records ledger History Run Link Capture).
 - split;first (left;by rewrite Prediction(low_low _(leqnn 39))).
   have Born:born choices before ledger=(if NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))then[::]else[::NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.FinishPrediction(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)]).
   { rewrite/born/NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born/NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.forceb Compressed State. destruct extra,upper;cbn;case:(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)));reflexivity. }
   rewrite Born. case NonBRU:(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))).
   { move=>cause Empty. contradiction. }
   move=>cause[Same|Empty];last contradiction. subst cause.
   exists(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.sequential_pc(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)).
   exists before,after,(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.sequential_pc(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)),(low 39(Store.acc 51298%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))),[::NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.FinishPrediction(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)].
   split;first exact(NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.legacy choices initial whole before after _ _ _(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.route_nonbru_prediction choices initial whole before after records Run Link Capture NonBRU)).
   split;first exact(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_here choices initial whole after). split;first by left. split;first reflexivity. by rewrite Prediction(low_low _(leqnn 39)).
Qed.
Theorem force choices reset_sample initial whole before after records ledger cache relay q seed pending extra:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 NutProof.FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.history choices initial whole before ledger ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->NutProof.IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole before cache relay q seed pending ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 NutProof.IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before) ->
 Store.acc 51294%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=from_nat 3 2 ->
 nth false(Store.acc 46500%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))1=false ->
 (extract 2 0(Store.acc 46564%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))==from_nat 3 4)=true ->
 Store.acc 51324%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=[::false] ->
 outcome choices initial whole before after ledger seed.
Proof.
 move=>Init Domain History Run Trace Link Capture State Offset Branch Force Ordinary.
 have Shape:NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.force_shape(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before).
 { split;first exact Ordinary. split;first (destruct extra;[right|left];exact State). exact(conj Offset(conj Branch Force)). }
 have[c1[r1[q1[p1[After Realized]]]]]:=IMCPCForceConcreteCursorStep.IMCPCForceConcreteCursorStep.actual_cursor choices reset_sample initial whole before after records cache relay q seed pending extra Init Domain Run Trace Link Capture State Offset Branch Force Ordinary.
 set claim1:=IMCPCForceConcreteCursorStep.IMCPCForceConcreteCursorStep.claim choices before.
 have Endpoint:NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim1=low 39(IMCExtraSixRequestFirstCF.IMCExtraSixRequestFirstCF.crossing_pc choices before).
 { have Width:size(NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim1)=39 by rewrite/claim1/IMCPCForceConcreteCursorStep.IMCPCForceConcreteCursorStep.claim/NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc size_cat size_low size_extract.
   have Low:low 39(NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim1)=NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim1 by rewrite -{1}Width low_size.
   have Result:=IMCPCForceConcreteCursorStep.IMCPCForceConcreteCursorStep.endpoint choices before. rewrite Low in Result. exact Result. }
 have Prediction:=IMCPCForceSequentialPrediction.IMCPCForceSequentialPrediction.actual_prediction choices initial whole before records Run Domain Capture Shape.
 exists c1,r1,q1,p1,claim1. split;first exact I. split;first exact After. split;first exact Realized. split.
 - rewrite Endpoint. constructor. exact(IMCPCForceExitPlan.IMCPCForceExitPlan.actual_plan choices initial whole before after records ledger History Run Domain Link Capture Shape).
 - split.
   + case:(boolP(extract 38 3(Store.acc 46564%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))==extract 38 3(Store.acc 46566%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))))=>/eqP Compatible.
     * left. rewrite Prediction Endpoint !(low_low _(leqnn 39)).
       have Good:=IMCPCForceBirthSound.IMCPCForceBirthSound.actual_compatible choices initial whole before records Run Capture Shape Compatible.
       rewrite /NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.plus4 (low_low _(leqnn 39)) in Good. exact Good.
     * right;left. exists(NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.ForceUpper(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)). split.
       -- rewrite/born(IMCPCForceExitPlan.IMCPCForceExitPlan.born_force _ _ _ Shape). apply List.in_or_app. right. by left.
       -- split;first exact Compatible.
          exists before,after,(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.plus4(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)),(low 39(IMCExtraSixRequestFirstCF.IMCExtraSixRequestFirstCF.crossing_pc choices before)),[::NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.ForceUpper(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)].
          split;first exact(NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.legacy choices initial whole before after _ _ _(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.route_physical choices initial whole before after _ _ _(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.force_birth choices initial whole before after records Run Link Capture Shape))).
          split;first exact(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_here choices initial whole after). split;first by left.
          split;[by rewrite Prediction !(low_low _(leqnn 39))|by rewrite Endpoint].
   + rewrite Endpoint. exact(IMCPCForceExitPlan.IMCPCForceExitPlan.pending_complete choices initial whole before after records ledger Run Link Capture Shape).
Qed.
Print Assumptions wait2.
End IMCPCActualCaptureOutcome.
