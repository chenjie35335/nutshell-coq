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
From NutProof Require IMCNormalFinishCursorStep IMCOffsetTwoBranchFinishCursorStep.
From NutProof Require IMCPCForceConcreteCursorStep IMCPCForceExitPlan IMCPCForceSequentialPrediction.
From NutProof Require IMCPCActualCaptureOutcome IMCPCOffsetTwoNoForceCursor IMCCaptureClassification IMCOrdinaryCaptureClassification.
Module IMCPCActualCaptureDispatcher.

Import NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.



























Lemma low_next_cf claim:low 39(NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim)=NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim.
Proof.
 destruct claim as[anchor|anchor offset|saved anchor jump|arch raw];cbn[NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc];try exact(low_low _ (leqnn 39)).
 have Width:size(cat(low 3 offset)(extract 38 3 anchor))=39 by rewrite size_cat size_low size_extract.
 by rewrite -{1}Width low_size.
Qed.
Theorem no_force choices reset_sample initial whole before after records ledger cache relay q seed pending extra:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 NutProof.FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.history choices initial whole before ledger ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->NutProof.IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole before cache relay q seed pending ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 NutProof.IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before) ->
 Store.acc 51294%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=from_nat 3 2 ->
 nth false(Store.acc 46500%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))1=false ->
 (extract 2 0(Store.acc 46564%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))==from_nat 3 4)=false ->
 Store.acc 51324%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=[::false] ->
 NutProof.IMCPCActualCaptureOutcome.IMCPCActualCaptureOutcome.outcome choices initial whole before after ledger seed.
Proof.
 move=>Init Domain History Run Trace Link Capture State Offset Branch Force Ordinary.
 have[c1[r1[q1[p1[After[Realized Prediction]]]]]]:=IMCPCOffsetTwoNoForceCursor.IMCPCOffsetTwoNoForceCursor.actual_step choices reset_sample initial whole before after records cache relay q seed pending extra Init Domain Run Trace Link Capture State Offset Branch Force Ordinary.
 have Low:low 39(Store.acc 51298%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=Store.acc 51298%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before).
 { rewrite -Prediction. exact(low_next_cf _). }
 exists c1,r1,q1,p1,(IMCPCOffsetTwoNoForceCursor.IMCPCOffsetTwoNoForceCursor.claim choices before).
 split;first exact I. split;first exact After. split;first exact Realized. split.
 - rewrite Prediction -{1}Low. constructor. exact(IMCPCActualCaptureExitPlans.IMCPCActualCaptureExitPlans.prediction_plan choices initial whole before after records ledger History Run Link Capture).
 - split;first (left;by rewrite Prediction(low_low _(leqnn 39))).
   have Born:NutProof.IMCPCActualCaptureOutcome.IMCPCActualCaptureOutcome.born choices before ledger=(if NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))then[::]else[::NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.FinishPrediction(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)]).
   { rewrite/NutProof.IMCPCActualCaptureOutcome.IMCPCActualCaptureOutcome.born/NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born/NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.forceb Ordinary State Offset Branch Force. destruct extra;cbn;case:(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)));reflexivity. }
   rewrite Born. case NonBRU:(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))).
   { move=>cause Empty. contradiction. }
   move=>cause[Same|Empty];last contradiction. subst cause.
   exists(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.sequential_pc(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)).
   exists before,after,(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.sequential_pc(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)),(low 39(Store.acc 51298%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))),[::NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.FinishPrediction(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)].
   split;first exact(NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.legacy choices initial whole before after _ _ _(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.route_nonbru_prediction choices initial whole before after records Run Link Capture NonBRU)).
   split;first exact(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_here choices initial whole after). split;first by left. split;first reflexivity.
   by rewrite Prediction(low_low _(leqnn 39)).
Qed.
Theorem actual_step choices reset_sample initial whole before after records ledger cache relay q seed pending claim:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 NutProof.FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.history choices initial whole before ledger ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->NutProof.IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole before cache relay q seed pending ->
 NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices before q pending claim ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 NutProof.IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before) ->NutProof.IMCPCActualCaptureOutcome.IMCPCActualCaptureOutcome.outcome choices initial whole before after ledger seed.
Proof.
 move=>Init Domain History Run Trace Cursor Link Capture.
 have[Wait2|[Wait3|[extra[State Offsets]]]]:=IMCCaptureClassification.IMCCaptureClassification.actual_capture_cases choices initial whole before records Run Capture.
 - exact(NutProof.IMCPCActualCaptureOutcome.IMCPCActualCaptureOutcome.wait2 choices reset_sample initial whole before after records ledger cache relay q seed pending claim Init Domain History Run Trace Cursor Link Capture Wait2).
 - exact(NutProof.IMCPCActualCaptureOutcome.IMCPCActualCaptureOutcome.wait3 choices reset_sample initial whole before after records ledger cache relay q seed pending Init Domain History Run Trace Link Capture Wait3).
 - have Encoding:=IBFHalfwordPCContract.IBFHalfwordPCContract.actual_compressed(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before).
   case Comp:(IBFHalfwordPCContract.IBFHalfwordPCContract.compressed(Store.acc 51300%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)))in Encoding.
   + destruct Offsets as[Zero|[Two|[Four|Six]]].
     * case Branch:(nth false(Store.acc 46500%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))0).
       -- exact(NutProof.IMCPCActualCaptureOutcome.IMCPCActualCaptureOutcome.compressed_finish choices reset_sample initial whole before after records ledger cache relay q seed pending extra false false Init Domain History Run Trace Link Capture State Zero Encoding Branch).
       -- exact(NutProof.IMCPCActualCaptureOutcome.IMCPCActualCaptureOutcome.compressed_retained choices reset_sample initial whole before after records ledger cache relay q seed pending extra false Init Domain History Run Trace Link Capture State Zero Encoding Branch).
     * exact(NutProof.IMCPCActualCaptureOutcome.IMCPCActualCaptureOutcome.compressed_finish choices reset_sample initial whole before after records ledger cache relay q seed pending extra false true Init Domain History Run Trace Link Capture State Two Encoding Logic.eq_refl).
     * case Branch:(nth false(Store.acc 46500%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))0).
       -- exact(NutProof.IMCPCActualCaptureOutcome.IMCPCActualCaptureOutcome.compressed_finish choices reset_sample initial whole before after records ledger cache relay q seed pending extra true false Init Domain History Run Trace Link Capture State Four Encoding Branch).
       -- exact(NutProof.IMCPCActualCaptureOutcome.IMCPCActualCaptureOutcome.compressed_retained choices reset_sample initial whole before after records ledger cache relay q seed pending extra true Init Domain History Run Trace Link Capture State Four Encoding Branch).
     * exact(NutProof.IMCPCActualCaptureOutcome.IMCPCActualCaptureOutcome.compressed_finish choices reset_sample initial whole before after records ledger cache relay q seed pending extra true true Init Domain History Run Trace Link Capture State Six Encoding Logic.eq_refl).
   + have[Valid[_[_[Mask _]]]]:=NutProof.IMCCaptureControlFacts.IMCCaptureControlFacts.actual_capture choices initial whole before records Run Capture.
     have[Zero|[Two|Four]]:=IMCOrdinaryCaptureClassification.IMCOrdinaryCaptureClassification.actual_allowed(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)extra State Encoding Mask Valid.
     * exact(NutProof.IMCPCActualCaptureOutcome.IMCPCActualCaptureOutcome.normal choices reset_sample initial whole before after records ledger cache relay q seed pending extra false Init Domain History Run Trace Link Capture State Zero Encoding).
     * case Branch:(nth false(Store.acc 46500%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))1).
       -- exact(NutProof.IMCPCActualCaptureOutcome.IMCPCActualCaptureOutcome.offset_two_branch choices reset_sample initial whole before after records ledger cache relay q seed pending extra Init Domain History Run Trace Link Capture State Two Branch Encoding).
       -- case Force:(extract 2 0(Store.acc 46564%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))==from_nat 3 4).
          ++ exact(NutProof.IMCPCActualCaptureOutcome.IMCPCActualCaptureOutcome.force choices reset_sample initial whole before after records ledger cache relay q seed pending extra Init Domain History Run Trace Link Capture State Two Branch Force Encoding).
          ++ exact(no_force choices reset_sample initial whole before after records ledger cache relay q seed pending extra Init Domain History Run Trace Link Capture State Two Branch Force Encoding).
     * exact(NutProof.IMCPCActualCaptureOutcome.IMCPCActualCaptureOutcome.normal choices reset_sample initial whole before after records ledger cache relay q seed pending extra true Init Domain History Run Trace Link Capture State Four Encoding).
Qed.
Print Assumptions actual_step.
End IMCPCActualCaptureDispatcher.
