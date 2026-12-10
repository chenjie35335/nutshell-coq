From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXIMSequentialPredictionExact DUTBranchPredictionControl DUTALUPredictedPCSource ALUPredictionAgreement DUTBranchTargetControl BranchALUInputSources IssuePredictionOwnerGhost PCPendingFetchQueue FrontendIMInstructionDomain EXFunctionExecutionPrefixes.
Module EXIMBranchNoRedirectPrediction.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module H:=EXFunctionHistory.EXFunctionHistory.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module Q:=PCPendingFetchQueue.PCPendingFetchQueue.
Theorem actual_prediction_matches_resolved choices reset_inputs initial whole k previous inputs states tokens stores owner issue
 (view:V.edge_view choices(F.Cycle k)previous inputs states)n:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 D.domain choices initial whole ->H.origin_history choices k states tokens stores ->
 EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.sources_reached choices initial whole stores ->
 T.ex_token tokens=Some owner ->stores owner=Some issue ->n<6 ->
 Store.acc 41617%num(A.lane_store view)=from_nat 7(DUTBranchResolvedTarget.DUTBranchResolvedTarget.function_code n) ->
 extract 1 0(Store.acc 41615%num(A.lane_store view))=[::true;true] ->
 Store.acc 41621%num(A.lane_store view)=[::true] ->
 Store.acc 45566%num(A.lane_store view)=[::false] ->
 Store.acc 41782%num(A.lane_store view)=Store.acc 7674%num(A.lane_store view).
Proof.
 move=>Init Domain History Sources Owner At Bound Function Ordinary Valid NoRedirect.
 have[Bru Selector]:=DUTBranchPredictionControl.DUTBranchPredictionControl.actual_control view n Bound Function.
 have[NotTaken|Matched]:=ALUPredictionAgreement.ALUPredictionAgreement.no_redirect_cases view Valid Bru NoRedirect.
 - have[Selected NotPredicted]:=NotTaken. rewrite Selector in Selected.
   have NotTakenValue:DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.predicate n(Store.acc 41619%num(A.lane_store view))(Store.acc 41618%num(A.lane_store view))=false.
   { case Taken:(DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.predicate n(Store.acc 41619%num(A.lane_store view))(Store.acc 41618%num(A.lane_store view)))in Selected|-*;first discriminate Selected. reflexivity. }
   have Seq:=proj1(EXIMSequentialPredictionExact.EXIMSequentialPredictionExact.same_owner_sequential_iff choices reset_inputs initial whole k previous inputs states tokens stores owner issue view Init Domain History Sources Owner At)NotPredicted.
   rewrite(DUTBranchTargetControl.DUTBranchTargetControl.resolved_target view n Bound Function Ordinary)NotTakenValue(BranchALUInputSources.BranchALUInputSources.pc view)P.fit_uint_low.
   change(Q.next39(low 39(Store.acc 7676%num(A.lane_store view)))=Store.acc 7674%num(A.lane_store view)).
   by rewrite Q.low39_advance -Seq.
 - have[_ Equal]:=Matched.
   have NPC:=IssuePredictionOwnerGhost.IssuePredictionOwnerGhost.same_owner_ex choices k previous inputs states tokens stores owner issue view History Owner At.
   have Width:size(Store.acc 7674%num(A.lane_store view))= 39.
   { by rewrite NPC /IssuePredictionOwnerGhost.IssuePredictionOwnerGhost.predicted P.fit_uint_low size_low. }
   by rewrite Equal(DUTALUPredictedPCSource.DUTALUPredictedPCSource.actual_route view)(P.fit_at_width 39 _ Width).
Qed.
Print Assumptions actual_prediction_matches_resolved.
End EXIMBranchNoRedirectPrediction.
