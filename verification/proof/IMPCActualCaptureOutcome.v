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
From NutProof Require IMPCActualCausalRoutes.
From NutProof Require IMPCActualSuccessorLedger IMPCWait2ExitPlan IMPCActualWait2Birth IMPCWait2SavedExistence IMWait2CursorStep IMFetchNextInputSpan.
From NutProof Require IMWait3CursorStep IMPCGeneratedWait3Birth IMPCActualLedgerLift IMPCActualCaptureExitPlans.
From NutProof Require IMNormalFinishCursorStep IMOffsetTwoBranchFinishCursorStep.
From NutProof Require IMPCForceConcreteCursorStep IMPCForceExitPlan IMPCForceSequentialPrediction.
Module IMPCActualCaptureOutcome.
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
Module R:=IMPCActualCausalRoutes.IMPCActualCausalRoutes.
Module SL:=IMPCActualSuccessorLedger.IMPCActualSuccessorLedger.
Definition plain_cursor(claim:J.cursor_claim):Prop:=match claim with J.OddBlocked _ _=>False|_=>True end.
Definition born choices(before:P.point choices)(ledger:Gen.ledger):=Gen.born(P.cycle choices before)(Debt.point_store choices before)(Gen.saved_source ledger).
Definition outcome choices initial whole(before after:P.point choices)ledger seed:Prop:=
 exists cache relay q pending claim,plain_cursor claim /\
 H.history choices initial whole after cache relay q seed pending /\J.cursor_realized choices after q pending claim /\
 inhabited(SL.exit_plan choices initial whole before after(J.next_cf_pc claim)(born choices before ledger)) /\
 K.cells_from(R.instance choices initial whole after)(low 39(Store.acc 51298%num(Debt.point_store choices before)))[::](J.next_cf_pc claim)(born choices before ledger) /\
 (forall cause,List.In cause(born choices before ledger) ->exists expected,R.pending choices initial whole after expected(J.next_cf_pc claim)cause).
Lemma waiting_chain choices current q pending claim:
 J.cursor_realized choices current q pending claim ->Store.acc 51294%num(Debt.point_store choices current)=from_nat 2 2 ->
 exists anchor,FetchRequestSourceChainMath.FetchRequestSourceChainMath.chain_from anchor
 (IMFetchRequestSourceList.IMFetchRequestSourceList.queued choices current q++IMFetchRequestSourceList.IMFetchRequestSourceList.pending_sources pending)
 (IMFetchQuietPCSuccessor.IMFetchQuietPCSuccessor.pc choices current).
Proof.
 move=>Cursor State. destruct claim as[anchor|anchor offset|saved anchor jump|architectural raw];cbn[J.cursor_realized]in Cursor.
 - destruct Cursor as[Mode Chain]. rewrite State in Mode. discriminate Mode.
 - destruct Cursor as[Mode[_ Chain]]. rewrite State in Mode. discriminate Mode.
 - destruct Cursor as[Mode[_ Chain]]. exists anchor. exact Chain.
 - destruct Cursor as[Mode Rest]. rewrite State in Mode. discriminate Mode.
Qed.
Theorem wait2 choices reset_sample initial whole before after records ledger cache relay q seed pending claim:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 Front.domain choices initial whole ->Gen.history choices initial whole before ledger ->
 S.execution choices initial whole before records ->H.history choices initial whole before cache relay q seed pending ->
 J.cursor_realized choices before q pending claim ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 F.capturing(Debt.point_store choices before) ->Store.acc 51294%num(Debt.point_store choices before)=from_nat 2 2 ->
 outcome choices initial whole before after ledger seed.
Proof.
 move=>Init Domain History Run Trace Cursor Link Capture State.
 have[anchor Chain]:=waiting_chain choices before q pending claim Cursor State.
 have[_[_[_[Input _]]]]:=F.actual_capture choices initial whole before records Run Domain Capture.
 have Active:is_zero(Store.acc 46570%num(Debt.point_store choices before))=false by rewrite Input.
 have PC:=IMFetchNextInputSpan.IMFetchNextInputSpan.actual_input_pc choices reset_sample initial whole before cache relay q seed pending anchor Init Domain Trace Chain Active.
 have[c1[r1[q1[p1[After Realized]]]]]:=IMWait2CursorStep.IMWait2CursorStep.actual_step choices reset_sample initial whole before after records cache relay q seed pending anchor Init Domain Run Trace Chain Link Capture State.
 rewrite -PC in Realized.
 exists c1,r1,q1,p1,(J.ExtraCursor(Store.acc 46566%num(Debt.point_store choices before))(from_nat 3 2)).
 split;first exact I. split;first exact After. split;first exact Realized.
 split.
 - exact(IMPCWait2ExitPlan.IMPCWait2ExitPlan.actual_plan choices initial whole before after records ledger History Run Domain Link Capture State).
 - have[id[store Source]]:=IMPCWait2SavedExistence.IMPCWait2SavedExistence.actual_saved_exists choices initial whole before ledger History State.
   split.
   + exact(IMPCActualWait2Birth.IMPCActualWait2Birth.actual_tail choices initial whole before after records ledger id store History Source Run Domain Link Capture State).
   + exact(IMPCActualWait2Birth.IMPCActualWait2Birth.pending_complete choices initial whole before after records ledger id store History Source Run Link Capture State).
Qed.
Theorem wait3 choices reset_sample initial whole before after records ledger cache relay q seed pending:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 Front.domain choices initial whole ->Gen.history choices initial whole before ledger ->
 S.execution choices initial whole before records ->H.history choices initial whole before cache relay q seed pending ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 F.capturing(Debt.point_store choices before) ->Store.acc 51294%num(Debt.point_store choices before)=from_nat 2 3 ->
 outcome choices initial whole before after ledger seed.
Proof.
 move=>Init Domain History Run Trace Link Capture State.
 have[c1[r1[q1[p1[After Realized]]]]]:=IMWait3CursorStep.IMWait3CursorStep.actual_step choices reset_sample initial whole before after records cache relay q seed pending Init Domain Run Trace Link Capture State.
 exists c1,r1,q1,p1,(J.AwaitInput(Store.acc 46564%num(Debt.point_store choices before))).
 split;first exact I. split;first exact After. split;first exact Realized. split.
 - constructor. exact(IMPCActualCaptureExitPlans.IMPCActualCaptureExitPlans.wait3_plan choices initial whole before after records ledger History Run Link Capture State).
 - split.
   + apply IMPCActualLedgerLift.IMPCActualLedgerLift.chain_lift.
     exact(IMPCGeneratedWait3Birth.IMPCGeneratedWait3Birth.actual_tail choices initial whole before after records(Gen.saved_source ledger)Run Domain Link Capture State).
   + move=>cause Member.
     have[expected Pending]:=IMPCGeneratedWait3Birth.IMPCGeneratedWait3Birth.pending_complete choices initial whole before after records(Gen.saved_source ledger)Run Link Capture State cause Member.
     exists expected. exact(IMPCActualLedgerLift.IMPCActualLedgerLift.pending_lift choices initial whole after expected _ cause Pending).
Qed.
Theorem normal choices reset_sample initial whole before after records ledger cache relay q seed pending extra upper:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 Front.domain choices initial whole ->Gen.history choices initial whole before ledger ->
 S.execution choices initial whole before records ->H.history choices initial whole before cache relay q seed pending ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 F.capturing(Debt.point_store choices before) ->
 Store.acc 51294%num(Debt.point_store choices before)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(Debt.point_store choices before)=from_nat 3(if upper then 4 else 0) ->
 outcome choices initial whole before after ledger seed.
Proof.
 move=>Init Domain History Run Trace Link Capture State Offset.
 have[c1[r1[q1[p1[After Realized]]]]]:=IMNormalFinishCursorStep.IMNormalFinishCursorStep.actual_step choices reset_sample initial whole before after records cache relay q seed pending extra upper Init Domain Run Trace Link Capture State Offset.
 exists c1,r1,q1,p1,(J.AwaitInput(Store.acc 51298%num(Debt.point_store choices before))).
 split;first exact I. split;first exact After. split;first exact Realized. split.
 - constructor. exact(IMPCActualCaptureExitPlans.IMPCActualCaptureExitPlans.prediction_plan choices initial whole before after records ledger History Run Link Capture).
 - split;first by left.
   have Born:born choices before ledger=(if E.is_bru(Store.acc 51300%num(Debt.point_store choices before))then[::]else[::J.FinishPrediction(P.cycle choices before)(Debt.point_store choices before)]).
   { rewrite/born/Gen.born/Gen.forceb State Offset. destruct extra,upper;cbn;case:(E.is_bru(Store.acc 51300%num(Debt.point_store choices before)));reflexivity. }
   rewrite Born. case NonBRU:(E.is_bru(Store.acc 51300%num(Debt.point_store choices before))).
   { move=>cause Empty. contradiction. }
   move=>cause[Same|Empty];last contradiction. subst cause.
   exists(Debt.plus4(Debt.point_store choices before)).
   exists before,after,(Debt.plus4(Debt.point_store choices before)),(low 39(Store.acc 51298%num(Debt.point_store choices before))),[::J.FinishPrediction(P.cycle choices before)(Debt.point_store choices before)].
   split;first exact(R.legacy choices initial whole before after _ _ _(Gen.route_nonbru_prediction choices initial whole before after records Run Link Capture NonBRU)).
   split;first exact(Debt.safe_here choices initial whole after). split;first by left. split;reflexivity.
Qed.
Theorem offset_two_branch choices reset_sample initial whole before after records ledger cache relay q seed pending extra:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 Front.domain choices initial whole ->Gen.history choices initial whole before ledger ->
 S.execution choices initial whole before records ->H.history choices initial whole before cache relay q seed pending ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 F.capturing(Debt.point_store choices before) ->
 Store.acc 51294%num(Debt.point_store choices before)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(Debt.point_store choices before)=from_nat 3 2 ->
 nth false(Store.acc 46500%num(Debt.point_store choices before))1=true ->
 outcome choices initial whole before after ledger seed.
Proof.
 move=>Init Domain History Run Trace Link Capture State Offset Branch.
 have[c1[r1[q1[p1[After Realized]]]]]:=IMOffsetTwoBranchFinishCursorStep.IMOffsetTwoBranchFinishCursorStep.actual_step choices reset_sample initial whole before after records cache relay q seed pending extra Init Domain Run Trace Link Capture State Offset Branch.
 exists c1,r1,q1,p1,(J.AwaitInput(Store.acc 51298%num(Debt.point_store choices before))).
 split;first exact I. split;first exact After. split;first exact Realized. split.
 - constructor. exact(IMPCActualCaptureExitPlans.IMPCActualCaptureExitPlans.prediction_plan choices initial whole before after records ledger History Run Link Capture).
 - split;first by left.
   have Born:born choices before ledger=(if E.is_bru(Store.acc 51300%num(Debt.point_store choices before))then[::]else[::J.FinishPrediction(P.cycle choices before)(Debt.point_store choices before)]).
   { rewrite/born/Gen.born/Gen.forceb State Offset Branch. destruct extra;cbn;case:(E.is_bru(Store.acc 51300%num(Debt.point_store choices before)));reflexivity. }
   rewrite Born. case NonBRU:(E.is_bru(Store.acc 51300%num(Debt.point_store choices before))).
   { move=>cause Empty. contradiction. }
   move=>cause[Same|Empty];last contradiction. subst cause.
   exists(Debt.plus4(Debt.point_store choices before)).
   exists before,after,(Debt.plus4(Debt.point_store choices before)),(low 39(Store.acc 51298%num(Debt.point_store choices before))),[::J.FinishPrediction(P.cycle choices before)(Debt.point_store choices before)].
   split;first exact(R.legacy choices initial whole before after _ _ _(Gen.route_nonbru_prediction choices initial whole before after records Run Link Capture NonBRU)).
   split;first exact(Debt.safe_here choices initial whole after). split;first by left. split;reflexivity.
Qed.
Theorem force choices reset_sample initial whole before after records ledger cache relay q seed pending extra:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 Front.domain choices initial whole ->Gen.history choices initial whole before ledger ->
 S.execution choices initial whole before records ->H.history choices initial whole before cache relay q seed pending ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 F.capturing(Debt.point_store choices before) ->
 Store.acc 51294%num(Debt.point_store choices before)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(Debt.point_store choices before)=from_nat 3 2 ->
 nth false(Store.acc 46500%num(Debt.point_store choices before))1=false ->
 (extract 2 0(Store.acc 46564%num(Debt.point_store choices before))==from_nat 3 4)=true ->
 outcome choices initial whole before after ledger seed.
Proof.
 move=>Init Domain History Run Trace Link Capture State Offset Branch Force.
 have Shape:Debt.force_shape(Debt.point_store choices before).
 { split;first (destruct extra;[right|left];exact State). exact(conj Offset(conj Branch Force)). }
 have[c1[r1[q1[p1[After Realized]]]]]:=IMPCForceConcreteCursorStep.IMPCForceConcreteCursorStep.actual_cursor choices reset_sample initial whole before after records cache relay q seed pending extra Init Domain Run Trace Link Capture State Offset Branch Force.
 set claim1:=IMPCForceConcreteCursorStep.IMPCForceConcreteCursorStep.claim choices before.
 have Endpoint:J.next_cf_pc claim1=low 39(IMExtraSixRequestFirstCF.IMExtraSixRequestFirstCF.crossing_pc choices before).
 { have Width:size(J.next_cf_pc claim1)=39 by rewrite/claim1/IMPCForceConcreteCursorStep.IMPCForceConcreteCursorStep.claim/J.next_cf_pc size_cat size_low size_extract.
   have Low:low 39(J.next_cf_pc claim1)=J.next_cf_pc claim1 by rewrite -{1}Width low_size.
   have Result:=IMPCForceConcreteCursorStep.IMPCForceConcreteCursorStep.endpoint choices before. rewrite Low in Result. exact Result. }
 have Prediction:=IMPCForceSequentialPrediction.IMPCForceSequentialPrediction.actual_prediction choices initial whole before records Run Domain Capture Shape.
 exists c1,r1,q1,p1,claim1. split;first exact I. split;first exact After. split;first exact Realized. split.
 - rewrite Endpoint. constructor. exact(IMPCForceExitPlan.IMPCForceExitPlan.actual_plan choices initial whole before after records ledger History Run Domain Link Capture Shape).
 - split.
   + case:(boolP(extract 38 3(Store.acc 46564%num(Debt.point_store choices before))==extract 38 3(Store.acc 46566%num(Debt.point_store choices before))))=>/eqP Compatible.
     * left. rewrite Prediction Endpoint !(low_low _(leqnn 39)).
       have Good:=IMPCForceBirthSound.IMPCForceBirthSound.actual_compatible choices initial whole before records Run Domain Capture Shape Compatible.
       rewrite /Debt.plus4 (low_low _(leqnn 39)) in Good. exact Good.
     * right;left. exists(J.ForceUpper(P.cycle choices before)(Debt.point_store choices before)). split.
       -- rewrite/born(IMPCForceExitPlan.IMPCForceExitPlan.born_force _ _ _ Shape). apply List.in_or_app. right. by left.
       -- split;first exact Compatible.
          exists before,after,(Debt.plus4(Debt.point_store choices before)),(low 39(IMExtraSixRequestFirstCF.IMExtraSixRequestFirstCF.crossing_pc choices before)),[::J.ForceUpper(P.cycle choices before)(Debt.point_store choices before)].
          split;first exact(R.legacy choices initial whole before after _ _ _(Gen.route_physical choices initial whole before after _ _ _(Debt.force_birth choices initial whole before after records Run Link Capture Shape))).
          split;first exact(Debt.safe_here choices initial whole after). split;first by left.
          split;[by rewrite Prediction !(low_low _(leqnn 39))|by rewrite Endpoint].
   + rewrite Endpoint. exact(IMPCForceExitPlan.IMPCForceExitPlan.pending_complete choices initial whole before after records ledger Run Link Capture Shape).
Qed.
Print Assumptions wait2.
End IMPCActualCaptureOutcome.
