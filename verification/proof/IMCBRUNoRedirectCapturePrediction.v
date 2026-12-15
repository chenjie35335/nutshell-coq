From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require FrontendDecoderOwnerWordSource IBFCapturedIMWord BranchALUInputSources IMNoExceptionActualPoint IMBRUNoRedirectControl IMJumpNoRedirectPrediction FrontendDecoderOwnerLedger IssuePredictionOwnerGhost IMNoExceptionSelectedArithmeticWB EXIMCBranchNoRedirectPrediction.
Module IMCBRUNoRedirectCapturePrediction.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem same_owner_prediction choices inputs initial current records entry last origins items sources owners owner issue id capture:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current entry last origins items sources owners ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current owner=Some issue ->
 owners owner=Some(id,capture) ->
 Store.acc 7674%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=low 39(Store.acc 51298%num capture).
Proof.
 move=>Past Flow Slot At Owner.
 have History:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.actual_origin choices inputs initial current records Past.
 have NPC:=IssuePredictionOwnerGhost.IssuePredictionOwnerGhost.same_owner_ex choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)owner issue(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)History Slot At.
 have[cfid[cfstore[Source[Event[PC[Prediction Branch]]]]]]:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.owner_source _ _ _ _ _ _ _ _ _ _ Flow owner issue At.
 rewrite Owner in Source. inversion Source;subst cfid cfstore.
 rewrite NPC /IssuePredictionOwnerGhost.IssuePredictionOwnerGhost.predicted At /EXFunctionHistory.EXFunctionHistory.field_value Prediction ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. reflexivity.
Qed.
Theorem owner_low_two choices initial whole current entry last origins items sources owners owner issue id capture:
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current entry last origins items sources owners ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current owner=Some issue ->owners owner=Some(id,capture) ->
 low 2(Store.acc 8378%num issue)=low 2(Store.acc 51300%num capture).
Proof.
 move=>Flow At Owner.
 have[cfid[cfstore[Source Word]]]:=FrontendDecoderOwnerWordSource.FrontendDecoderOwnerWordSource.owner_word _ _ _ _ _ _ _ _ _ _ Flow owner issue At.
 rewrite Owner in Source. inversion Source;subst cfid cfstore. clear Source.
 have[cfid[cfstore[Source[Event Rest]]]]:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.owner_source _ _ _ _ _ _ _ _ _ _ Flow owner issue At.
 rewrite Owner in Source. inversion Source;subst cfid cfstore.
 destruct Event as[older[oldinputs[oldstates[oldentry[view[History[Same Conditions]]]]]]].
 rewrite Word ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _(erefl true:2<=64))Same.
 exact(IBFCapturedIMWord.IBFCapturedIMWord.output_low_two view).
Qed.
Theorem owner_alu_low_two choices inputs initial current records entry last origins items sources owners owner issue id capture:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current entry last origins items sources owners ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current owner=Some issue ->owners owner=Some(id,capture) ->
 extract 1 0(Store.acc 41615%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=low 2(Store.acc 51300%num capture).
Proof.
 move=>Past Flow Slot At Owner.
 have History:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.actual_origin choices inputs initial current records Past.
 have[words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection _ _ _ _ _ History.
 have[Instructions _]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence _ _ _ _ _ Words _(ActualFlatEdgeView.ActualFlatEdgeView.view_root(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
 have Word:=Instructions owner Slot. rewrite(Projection owner)At in Word. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Word.
 rewrite(BranchALUInputSources.BranchALUInputSources.instruction(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))Word ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent IBFCapturedIMWord.IBFCapturedIMWord.extract_zero ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _(erefl true:2<=64)).
 exact(owner_low_two _ _ _ _ _ _ _ _ _ _ _ _ _ _ Flow At Owner).
Qed.
Theorem owner_branch_encoding choices inputs initial current records entry last origins items sources owners owner issue id capture:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current entry last origins items sources owners ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current owner=Some issue ->owners owner=Some(id,capture) ->
 (extract 1 0(Store.acc 41615%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=[::true;true] \/
 extract 1 0(Store.acc 41615%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=[::true;false]) ->
 extract 1 0(Store.acc 41615%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=
 (if IBFHalfwordPCContract.IBFHalfwordPCContract.compressed(Store.acc 51300%num capture)then[::true;false]else[::true;true]).
Proof.
 move=>Past Flow Slot At Owner Cases.
 have Low:=owner_alu_low_two _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Past Flow Slot At Owner.
 rewrite/IBFHalfwordPCContract.IBFHalfwordPCContract.compressed (IBFCapturedIMWord.IBFCapturedIMWord.extract_zero 1(Store.acc 51300%num capture)) -Low.
 destruct Cases as[Encoding|Encoding];by rewrite Encoding.
Qed.
Theorem jump_same_capture choices inputs initial current records entry last origins items sources owners owner issue id capture wbinputs wbstates code
 (wb:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)wbinputs wbstates):
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current entry last origins items sources owners ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current owner=Some issue ->owners owner=Some(id,capture) ->
 is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.active(ActualRegisterLane.ActualRegisterLane.lane_store wb)7921%num=true ->Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store wb)=[::false] ->
 List.In code [::88;90;92;94] ->Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 7 code ->
 Store.acc 41621%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::true] ->
 Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store wb)=low 39(Store.acc 51298%num capture).
Proof.
 move=>Past Flow Slot At Owner Capture Active NoRedirect Code Function Valid.
 have[NoALU Target]:=IMBRUNoRedirectControl.IMBRUNoRedirectControl.captured_no_redirect _ _ _ _ _ _ _ _ (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)wb Capture Active NoRedirect.
 have Match:=IMJumpNoRedirectPrediction.IMJumpNoRedirectPrediction.no_redirect_prediction(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)code Code Function Valid NoALU.
 have Prediction:=same_owner_prediction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Past Flow Slot At Owner.
 rewrite Target Match Prediction ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !low_low;reflexivity.
Qed.
Lemma actual_sources choices initial whole current records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.sources_reached choices initial whole(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current).
Proof.
 move=>Past. induction Past as[reset_inputs inputs states view Init Eval Prefix Trace|before after records Past IH Link Eval].
 - move=>id source At. discriminate At.
 - have Update:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices after=EXFunctionHistory.EXFunctionHistory.record_issue(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before).
   { destruct Link;reflexivity. }
   rewrite Update. apply EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.record_reached;first exact IH.
   exact(IMNoExceptionActualPoint.IMNoExceptionActualPoint.reached choices initial whole before records Past).
Qed.
Theorem branch_same_capture choices inputs initial current records entry last origins items sources owners owner issue id capture wbinputs wbstates n
 (wb:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)wbinputs wbstates):
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current entry last origins items sources owners ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current owner=Some issue ->owners owner=Some(id,capture) ->
 is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.active(ActualRegisterLane.ActualRegisterLane.lane_store wb)7921%num=true ->Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store wb)=[::false] ->
 n<6 ->Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 7(DUTBranchResolvedTarget.DUTBranchResolvedTarget.function_code n) ->
 extract 1 0(Store.acc 41615%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=
 (if IBFHalfwordPCContract.IBFHalfwordPCContract.compressed(Store.acc 51300%num capture)then[::true;false]else[::true;true]) ->
 Store.acc 41621%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::true] ->
 Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store wb)=low 39(Store.acc 51298%num capture).
Proof.
 move=>Past Flow Slot At Owner Capture Active NoRedirect Bound Function Encoding Valid.
 have History:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.actual_origin choices inputs initial current records Past.
 have[cfid[cfstore[Source[Event[PC[Prediction Branch]]]]]]:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.owner_source _ _ _ _ _ _ _ _ _ _ Flow owner issue At.
 rewrite Owner in Source. inversion Source;subst cfid cfstore.
 have[NoALU Target]:=IMBRUNoRedirectControl.IMBRUNoRedirectControl.captured_no_redirect _ _ _ _ _ _ _ _ (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)wb Capture Active NoRedirect.
 have Match:=EXIMCBranchNoRedirectPrediction.EXIMCBranchNoRedirectPrediction.actual_prediction_matches_resolved choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)owner issue capture id(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)n History Slot At Event PC Prediction Branch Bound Function Encoding Valid NoALU.
 have Predicted:=same_owner_prediction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Past Flow Slot At Owner.
 by rewrite Target Match Predicted(low_low _(leqnn 39)).
Qed.
End IMCBRUNoRedirectCapturePrediction.
