From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require IMNoExceptionActualPoint IMBRUNoRedirectControl IMJumpNoRedirectPrediction FrontendDecoderOwnerLedger IssuePredictionOwnerGhost IMNoExceptionSelectedArithmeticWB EXIMBranchNoRedirectPrediction.
Module IMBRUNoRedirectCapturePrediction.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module H:=EXFunctionHistory.EXFunctionHistory.
Module F:=LoFormalExpr.LoFormalExpr.
Module X:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module O:=IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.
Module Pred:=IssuePredictionOwnerGhost.IssuePredictionOwnerGhost.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Theorem same_owner_prediction choices inputs initial current records entry last origins items sources owners owner issue id capture:
 S.execution choices initial(Prefix.samples inputs)current records ->
 G.flow choices initial(Prefix.samples inputs)current entry last origins items sources owners ->
 T.ex_token(P.tokens choices current)=Some owner ->P.stores choices current owner=Some issue ->
 owners owner=Some(id,capture) ->
 Store.acc 7674%num(A.lane_store(P.actual choices current))=low 39(Store.acc 51298%num capture).
Proof.
 move=>Past Flow Slot At Owner.
 have History:=@O.actual_origin choices inputs initial current records Past.
 have NPC:=Pred.same_owner_ex choices(P.cycle choices current)(P.previous choices current)(P.inputs choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)owner issue(P.actual choices current)History Slot At.
 have[cfid[cfstore[Source[Event[PC[Prediction Branch]]]]]]:=G.owner_source _ _ _ _ _ _ _ _ _ _ Flow owner issue At.
 rewrite Owner in Source. inversion Source;subst cfid cfstore.
 rewrite NPC /Pred.predicted At /H.field_value Prediction X.fit_idempotent X.fit_uint_low. reflexivity.
Qed.
Theorem jump_same_capture choices inputs initial current records entry last origins items sources owners owner issue id capture wbinputs wbstates code
 (wb:V.edge_view choices(F.Cycle(P.cycle choices current).+1)(P.states choices current)wbinputs wbstates):
 S.execution choices initial(Prefix.samples inputs)current records ->
 G.flow choices initial(Prefix.samples inputs)current entry last origins items sources owners ->
 T.ex_token(P.tokens choices current)=Some owner ->P.stores choices current owner=Some issue ->owners owner=Some(id,capture) ->
 is_zero(Store.acc 8256%num(A.lane_store(P.actual choices current)))=false ->
 T.active(A.lane_store wb)7921%num=true ->Store.acc 46584%num(A.lane_store wb)=[::false] ->
 List.In code [::88;90;92;94] ->Store.acc 41617%num(A.lane_store(P.actual choices current))=from_nat 7 code ->
 Store.acc 41621%num(A.lane_store(P.actual choices current))=[::true] ->
 Store.acc 46586%num(A.lane_store wb)=low 39(Store.acc 51298%num capture).
Proof.
 move=>Past Flow Slot At Owner Capture Active NoRedirect Code Function Valid.
 have[NoALU Target]:=IMBRUNoRedirectControl.IMBRUNoRedirectControl.captured_no_redirect _ _ _ _ _ _ _ _ (P.actual choices current)wb Capture Active NoRedirect.
 have Match:=IMJumpNoRedirectPrediction.IMJumpNoRedirectPrediction.no_redirect_prediction(P.actual choices current)code Code Function Valid NoALU.
 have Prediction:=same_owner_prediction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Past Flow Slot At Owner.
 rewrite Target Match Prediction X.fit_uint_low !low_low;reflexivity.
Qed.
Lemma actual_sources choices initial whole current records:
 S.execution choices initial whole current records ->
 EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.sources_reached choices initial whole(P.stores choices current).
Proof.
 move=>Past. induction Past as[reset_inputs inputs states view Init Eval Prefix Trace|before after records Past IH Link Eval].
 - move=>id source At. discriminate At.
 - have Update:P.stores choices after=H.record_issue(P.cycle choices before)(A.lane_store(P.actual choices before))(P.stores choices before).
   { destruct Link;reflexivity. }
   rewrite Update. apply EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.record_reached;first exact IH.
   exact(IMNoExceptionActualPoint.IMNoExceptionActualPoint.reached choices initial whole before records Past).
Qed.
Theorem branch_same_capture choices inputs initial current records entry last origins items sources owners owner issue id capture wbinputs wbstates n
 (wb:V.edge_view choices(F.Cycle(P.cycle choices current).+1)(P.states choices current)wbinputs wbstates):
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain choices initial(Prefix.samples inputs) ->
 S.execution choices initial(Prefix.samples inputs)current records ->
 G.flow choices initial(Prefix.samples inputs)current entry last origins items sources owners ->
 T.ex_token(P.tokens choices current)=Some owner ->P.stores choices current owner=Some issue ->owners owner=Some(id,capture) ->
 is_zero(Store.acc 8256%num(A.lane_store(P.actual choices current)))=false ->
 T.active(A.lane_store wb)7921%num=true ->Store.acc 46584%num(A.lane_store wb)=[::false] ->
 n<6 ->Store.acc 41617%num(A.lane_store(P.actual choices current))=from_nat 7(DUTBranchResolvedTarget.DUTBranchResolvedTarget.function_code n) ->
 extract 1 0(Store.acc 41615%num(A.lane_store(P.actual choices current)))=[::true;true] ->
 Store.acc 41621%num(A.lane_store(P.actual choices current))=[::true] ->
 Store.acc 46586%num(A.lane_store wb)=low 39(Store.acc 51298%num capture).
Proof.
 move=>Init Domain Past Flow Slot At Owner Capture Active NoRedirect Bound Function Ordinary Valid.
 have[NoALU Target]:=IMBRUNoRedirectControl.IMBRUNoRedirectControl.captured_no_redirect _ _ _ _ _ _ _ _ (P.actual choices current)wb Capture Active NoRedirect.
 have History:=@O.actual_origin choices inputs initial current records Past.
 have Sources:=actual_sources _ _ _ _ _ Past.
 have Match:=EXIMBranchNoRedirectPrediction.EXIMBranchNoRedirectPrediction.actual_prediction_matches_resolved choices _ initial(Prefix.samples inputs)(P.cycle choices current)(P.previous choices current)(P.inputs choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)owner issue(P.actual choices current)n Init Domain History Sources Slot At Bound Function Ordinary Valid NoALU.
 have Prediction:=same_owner_prediction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Past Flow Slot At Owner.
 by rewrite Target Match Prediction(low_low _(leqnn 39)).
Qed.
End IMBRUNoRedirectCapturePrediction.
