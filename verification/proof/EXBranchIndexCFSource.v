From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FrontendCFBranchIndexSourcePrefix DUTQueueBranchIndexCaptureInput EXIssueBranchIndexHistory DUTALUBranchIndexRoute IssuePredictionOwnerGhost EXFunctionIssueWitness EXFunctionExecutionPrefixes ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module EXBranchIndexCFSource.









Lemma recorded_alias choices k states tokens stores owner issue:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->stores owner=Some issue ->
 Store.acc 8344%num issue=LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 8108%num issue).
Proof.
 move=>History At.
 have[origins[_ Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources choices k states tokens stores History.
 have[older[inputs[past[prior[view[Prefix[Same Capture]]]]]]]:=Witness owner issue At.
 rewrite Same. exact(DUTQueueBranchIndexCaptureInput.DUTQueueBranchIndexCaptureInput.actual_capture_input view 0(or_introl Logic.eq_refl)).
Qed.
Theorem same_owner_source choices reset_inputs initial whole k previous inputs states tokens stores owner issue
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.sources_reached choices initial whole stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->stores owner=Some issue ->
 exists fid source,
 fid<owner /\DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices fid source /\
 DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole fid source /\
 Store.acc 8141%num issue=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num source) /\
 Store.acc 7674%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51298%num source) /\
 Store.acc 41581%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 51296%num source).
Proof.
 move=>Initialize History Sources Owner At.
 have[fid[source[Earlier[Capture[Reached[PC[Prediction Branch]]]]]]]:=FrontendCFBranchIndexSourcePrefix.FrontendCFBranchIndexSourcePrefix.recorded_owner_same_prefix choices reset_inputs initial whole k states tokens stores owner issue Initialize History Sources At.
 have Index:=EXIssueBranchIndexHistory.EXIssueBranchIndexHistory.same_history choices k states tokens stores History _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view)owner Owner.
 rewrite At in Index. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Index.
 rewrite(recorded_alias choices k states tokens stores owner issue History At)Branch !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Index.
 have NPC:=IssuePredictionOwnerGhost.IssuePredictionOwnerGhost.same_owner_ex choices k previous inputs states tokens stores owner issue view History Owner At.
 unfold IssuePredictionOwnerGhost.IssuePredictionOwnerGhost.predicted in NPC. rewrite At in NPC. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in NPC.
 rewrite Prediction ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in NPC.
 exists fid,source. split;first exact Earlier. split;first exact Capture. split;first exact Reached.
 split;first exact PC. split;first exact NPC.
 by rewrite(DUTALUBranchIndexRoute.DUTALUBranchIndexRoute.actual_route view)Index ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Print Assumptions recorded_alias.
Print Assumptions same_owner_source.
End EXBranchIndexCFSource.
