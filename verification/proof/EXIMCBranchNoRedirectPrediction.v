From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require BranchPCRFJointResolvedStep EXIMCSequentialPredictionExact DUTBranchPredictionControl DUTALUPredictedPCSource ALUPredictionAgreement DUTBranchTargetControl BranchALUInputSources IssuePredictionOwnerGhost PCPendingFetchQueue FrontendIMInstructionDomain EXFunctionExecutionPrefixes DUTCBranchTargetControl.
Module EXIMCBranchNoRedirectPrediction.










Theorem actual_prediction_matches_resolved choices k previous inputs states tokens stores owner issue source fid
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)n:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->stores owner=Some issue ->
 DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices fid source ->
 Store.acc 8141%num issue=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num source) ->
 Store.acc 8140%num issue=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51298%num source) ->
 Store.acc 8108%num issue=LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 51296%num source) ->
 n<6 ->Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(DUTBranchResolvedTarget.DUTBranchResolvedTarget.function_code n) ->
 extract 1 0(Store.acc 41615%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=
 (if IBFHalfwordPCContract.IBFHalfwordPCContract.compressed(Store.acc 51300%num source)then [::true;false]else[::true;true]) ->
 Store.acc 41621%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 45566%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 41782%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 7674%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>History Owner At Capture PC Prediction Index Bound Function Encoding Valid NoRedirect.
 have[Bru Selector]:=DUTBranchPredictionControl.DUTBranchPredictionControl.actual_control view n Bound Function.
 have[NotTaken|Matched]:=ALUPredictionAgreement.ALUPredictionAgreement.no_redirect_cases view Valid Bru NoRedirect.
 - have[Selected NotPredicted]:=NotTaken. rewrite Selector in Selected.
   have NotTakenValue:DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.predicate n(Store.acc 41619%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
   { case Taken:(DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.predicate n(Store.acc 41619%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Selected|-*;first discriminate Selected. reflexivity. }
   have Seq:=proj1(EXIMCSequentialPredictionExact.EXIMCSequentialPredictionExact.same_owner_sequential_iff choices k previous inputs states tokens stores owner issue source fid view History Owner At Capture PC Prediction Index)NotPredicted.
   case Compressed:(IBFHalfwordPCContract.IBFHalfwordPCContract.compressed(Store.acc 51300%num source))in Encoding Seq|-*.
   + rewrite(DUTCBranchTargetControl.DUTCBranchTargetControl.resolved_target view n Bound Function Encoding)NotTakenValue(BranchALUInputSources.BranchALUInputSources.pc view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
     apply Logic.eq_sym. apply(Logic.eq_trans Seq).
     apply BranchPCRFJointResolvedStep.BranchPCRFJointResolvedStep.add_low39. by rewrite(low_low _(leqnn 39)).
   + rewrite(DUTBranchTargetControl.DUTBranchTargetControl.resolved_target view n Bound Function Encoding)NotTakenValue(BranchALUInputSources.BranchALUInputSources.pc view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
     change(PCPendingFetchQueue.PCPendingFetchQueue.next39(low 39(Store.acc 7676%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=Store.acc 7674%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
     by rewrite PCPendingFetchQueue.PCPendingFetchQueue.low39_advance -Seq.
 - have[_ Equal]:=Matched.
   have NPC:=IssuePredictionOwnerGhost.IssuePredictionOwnerGhost.same_owner_ex choices k previous inputs states tokens stores owner issue view History Owner At.
   have Width:size(Store.acc 7674%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=39.
   { by rewrite NPC /IssuePredictionOwnerGhost.IssuePredictionOwnerGhost.predicted ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
   by rewrite Equal(DUTALUPredictedPCSource.DUTALUPredictedPCSource.actual_route view)(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 39 _ Width).
Qed.
Print Assumptions actual_prediction_matches_resolved.
End EXIMCBranchNoRedirectPrediction.
