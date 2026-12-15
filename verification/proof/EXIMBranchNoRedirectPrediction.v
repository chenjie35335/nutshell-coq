From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXIMSequentialPredictionExact DUTBranchPredictionControl DUTALUPredictedPCSource ALUPredictionAgreement DUTBranchTargetControl BranchALUInputSources IssuePredictionOwnerGhost PCPendingFetchQueue FrontendIMInstructionDomain EXFunctionExecutionPrefixes.
Module EXIMBranchNoRedirectPrediction.










Theorem actual_prediction_matches_resolved choices reset_inputs initial whole k previous inputs states tokens stores owner issue
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)n:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain choices initial whole ->EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.sources_reached choices initial whole stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->stores owner=Some issue ->n<6 ->
 Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(DUTBranchResolvedTarget.DUTBranchResolvedTarget.function_code n) ->
 extract 1 0(Store.acc 41615%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true] ->
 Store.acc 41621%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 45566%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 41782%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 7674%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Init Domain History Sources Owner At Bound Function Ordinary Valid NoRedirect.
 have[Bru Selector]:=DUTBranchPredictionControl.DUTBranchPredictionControl.actual_control view n Bound Function.
 have[NotTaken|Matched]:=ALUPredictionAgreement.ALUPredictionAgreement.no_redirect_cases view Valid Bru NoRedirect.
 - have[Selected NotPredicted]:=NotTaken. rewrite Selector in Selected.
   have NotTakenValue:DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.predicate n(Store.acc 41619%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
   { case Taken:(DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.predicate n(Store.acc 41619%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Selected|-*;first discriminate Selected. reflexivity. }
   have Seq:=proj1(EXIMSequentialPredictionExact.EXIMSequentialPredictionExact.same_owner_sequential_iff choices reset_inputs initial whole k previous inputs states tokens stores owner issue view Init Domain History Sources Owner At)NotPredicted.
   rewrite(DUTBranchTargetControl.DUTBranchTargetControl.resolved_target view n Bound Function Ordinary)NotTakenValue(BranchALUInputSources.BranchALUInputSources.pc view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
   change(PCPendingFetchQueue.PCPendingFetchQueue.next39(low 39(Store.acc 7676%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=Store.acc 7674%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
   by rewrite PCPendingFetchQueue.PCPendingFetchQueue.low39_advance -Seq.
 - have[_ Equal]:=Matched.
   have NPC:=IssuePredictionOwnerGhost.IssuePredictionOwnerGhost.same_owner_ex choices k previous inputs states tokens stores owner issue view History Owner At.
   have Width:size(Store.acc 7674%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 39.
   { by rewrite NPC /IssuePredictionOwnerGhost.IssuePredictionOwnerGhost.predicted ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
   by rewrite Equal(DUTALUPredictedPCSource.DUTALUPredictedPCSource.actual_route view)(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 39 _ Width).
Qed.
Print Assumptions actual_prediction_matches_resolved.
End EXIMBranchNoRedirectPrediction.
