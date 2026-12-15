From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require IMNoExceptionActualPoint IMBRUNoRedirectControl IMJumpNoRedirectPrediction FrontendDecoderOwnerLedger IssuePredictionOwnerGhost IMNoExceptionSelectedArithmeticWB EXIMBranchNoRedirectPrediction.
Module IMBRUNoRedirectCapturePrediction.













Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem same_owner_prediction choices inputs initial current records entry last origins items sources owners owner issue id capture:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 NutProof.FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current entry last origins items sources owners ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current owner=Some issue ->
 owners owner=Some(id,capture) ->
 Store.acc 7674%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=low 39(Store.acc 51298%num capture).
Proof.
 move=>Past Flow Slot At Owner.
 have History:=@NutProof.IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.actual_origin choices inputs initial current records Past.
 have NPC:=NutProof.IssuePredictionOwnerGhost.IssuePredictionOwnerGhost.same_owner_ex choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)owner issue(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)History Slot At.
 have[cfid[cfstore[Source[Event[PC[Prediction Branch]]]]]]:=NutProof.FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.owner_source _ _ _ _ _ _ _ _ _ _ Flow owner issue At.
 rewrite Owner in Source. inversion Source;subst cfid cfstore.
 rewrite NPC /NutProof.IssuePredictionOwnerGhost.IssuePredictionOwnerGhost.predicted At /NutProof.EXFunctionHistory.EXFunctionHistory.field_value Prediction NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. reflexivity.
Qed.
Theorem jump_same_capture choices inputs initial current records entry last origins items sources owners owner issue id capture wbinputs wbstates code
 (wb:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)wbinputs wbstates):
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 NutProof.FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current entry last origins items sources owners ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current owner=Some issue ->owners owner=Some(id,capture) ->
 is_zero(Store.acc 8256%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.active(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store wb)7921%num=true ->Store.acc 46584%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store wb)=[::false] ->
 List.In code [::88;90;92;94] ->Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 7 code ->
 Store.acc 41621%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::true] ->
 Store.acc 46586%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store wb)=low 39(Store.acc 51298%num capture).
Proof.
 move=>Past Flow Slot At Owner Capture Active NoRedirect Code Function Valid.
 have[NoALU Target]:=IMBRUNoRedirectControl.IMBRUNoRedirectControl.captured_no_redirect _ _ _ _ _ _ _ _ (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)wb Capture Active NoRedirect.
 have Match:=IMJumpNoRedirectPrediction.IMJumpNoRedirectPrediction.no_redirect_prediction(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)code Code Function Valid NoALU.
 have Prediction:=same_owner_prediction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Past Flow Slot At Owner.
 rewrite Target Match Prediction NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !low_low;reflexivity.
Qed.
Lemma actual_sources choices initial whole current records:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.sources_reached choices initial whole(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current).
Proof.
 move=>Past. induction Past as[reset_inputs inputs states view Init Eval Prefix Trace|before after records Past IH Link Eval].
 - move=>id source At. discriminate At.
 - have Update:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices after=NutProof.EXFunctionHistory.EXFunctionHistory.record_issue(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before).
   { destruct Link;reflexivity. }
   rewrite Update. apply EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.record_reached;first exact IH.
   exact(IMNoExceptionActualPoint.IMNoExceptionActualPoint.reached choices initial whole before records Past).
Qed.
Theorem branch_same_capture choices inputs initial current records entry last origins items sources owners owner issue id capture wbinputs wbstates n
 (wb:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)wbinputs wbstates):
 LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 NutProof.FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current entry last origins items sources owners ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current owner=Some issue ->owners owner=Some(id,capture) ->
 is_zero(Store.acc 8256%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.active(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store wb)7921%num=true ->Store.acc 46584%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store wb)=[::false] ->
 n<6 ->Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 7(DUTBranchResolvedTarget.DUTBranchResolvedTarget.function_code n) ->
 extract 1 0(Store.acc 41615%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=[::true;true] ->
 Store.acc 41621%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::true] ->
 Store.acc 46586%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store wb)=low 39(Store.acc 51298%num capture).
Proof.
 move=>Init Domain Past Flow Slot At Owner Capture Active NoRedirect Bound Function Ordinary Valid.
 have[NoALU Target]:=IMBRUNoRedirectControl.IMBRUNoRedirectControl.captured_no_redirect _ _ _ _ _ _ _ _ (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)wb Capture Active NoRedirect.
 have History:=@NutProof.IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.actual_origin choices inputs initial current records Past.
 have Sources:=actual_sources _ _ _ _ _ Past.
 have Match:=EXIMBranchNoRedirectPrediction.EXIMBranchNoRedirectPrediction.actual_prediction_matches_resolved choices _ initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)owner issue(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)n Init Domain History Sources Slot At Bound Function Ordinary Valid NoALU.
 have Prediction:=same_owner_prediction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Past Flow Slot At Owner.
 by rewrite Target Match Prediction(low_low _(leqnn 39)).
Qed.
End IMBRUNoRedirectCapturePrediction.
