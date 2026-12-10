From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FrontendCFBranchIndexSourcePrefix DUTQueueBranchIndexCaptureInput EXIssueBranchIndexHistory DUTALUBranchIndexRoute IssuePredictionOwnerGhost EXFunctionIssueWitness EXFunctionExecutionPrefixes ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module EXBranchIndexCFSource.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module H:=EXFunctionHistory.EXFunctionHistory.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module E:=DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Lemma recorded_alias choices k states tokens stores owner issue:
 H.origin_history choices k states tokens stores ->stores owner=Some issue ->
 Store.acc 8344%num issue=C.fit(Fuint 4)(Store.acc 8108%num issue).
Proof.
 move=>History At.
 have[origins[_ Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources choices k states tokens stores History.
 have[older[inputs[past[prior[view[Prefix[Same Capture]]]]]]]:=Witness owner issue At.
 rewrite Same. exact(DUTQueueBranchIndexCaptureInput.DUTQueueBranchIndexCaptureInput.actual_capture_input view 0(or_introl Logic.eq_refl)).
Qed.
Theorem same_owner_source choices reset_inputs initial whole k previous inputs states tokens stores owner issue
 (view:V.edge_view choices(F.Cycle k)previous inputs states):
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 H.origin_history choices k states tokens stores ->
 EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.sources_reached choices initial whole stores ->
 T.ex_token tokens=Some owner ->stores owner=Some issue ->
 exists fid source,
 fid<owner /\DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices fid source /\
 E.reached choices initial whole fid source /\
 Store.acc 8141%num issue=C.fit(Fuint 39)(Store.acc 51299%num source) /\
 Store.acc 7674%num(A.lane_store view)=C.fit(Fuint 39)(Store.acc 51298%num source) /\
 Store.acc 41581%num(A.lane_store view)=C.fit(Fuint 4)(Store.acc 51296%num source).
Proof.
 move=>Initialize History Sources Owner At.
 have[fid[source[Earlier[Capture[Reached[PC[Prediction Branch]]]]]]]:=FrontendCFBranchIndexSourcePrefix.FrontendCFBranchIndexSourcePrefix.recorded_owner_same_prefix choices reset_inputs initial whole k states tokens stores owner issue Initialize History Sources At.
 have Index:=EXIssueBranchIndexHistory.EXIssueBranchIndexHistory.same_history choices k states tokens stores History _ (V.view_root view)owner Owner.
 rewrite At in Index. cbn[H.field_value]in Index.
 rewrite(recorded_alias choices k states tokens stores owner issue History At)Branch !P.fit_idempotent in Index.
 have NPC:=IssuePredictionOwnerGhost.IssuePredictionOwnerGhost.same_owner_ex choices k previous inputs states tokens stores owner issue view History Owner At.
 unfold IssuePredictionOwnerGhost.IssuePredictionOwnerGhost.predicted in NPC. rewrite At in NPC. cbn[H.field_value]in NPC.
 rewrite Prediction P.fit_idempotent in NPC.
 exists fid,source. split;first exact Earlier. split;first exact Capture. split;first exact Reached.
 split;first exact PC. split;first exact NPC.
 by rewrite(DUTALUBranchIndexRoute.DUTALUBranchIndexRoute.actual_route view)Index P.fit_idempotent.
Qed.
Print Assumptions recorded_alias.
Print Assumptions same_owner_source.
End EXBranchIndexCFSource.
