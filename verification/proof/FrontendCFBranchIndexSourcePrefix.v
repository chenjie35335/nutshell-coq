From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTQueueBranchIndexOriginIssue FrontendBranchIndexOwnerHistory DUTQueuePredictionOriginIssue FrontendCFPairOwner FrontendPCExactPrefixHistory FetchJointReachedPrefix DUTFrontendPipelineExecution EXFunctionExecutionPrefixes EXFunctionIssueWitness DUTQueueIssueOrigin DUTQueueNoSecondCapture DUTQueueFrontendCapture DUTQueueOriginWrittenHistory DUTQueuePointerCanonicalStep DUTQueueHeadActual DUTQueueEnqueueControl DUTFrontendPipelineInputRoute DUTFrontendPipelineHistory DUTFrontendPipelineWitness FrontendPCOwnerHistory DUTQueuePayloadOriginIssue DUTQueuePayloadOrigin DUTQueuePayloadIssueBindings ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module FrontendCFBranchIndexSourcePrefix.








Lemma reached_extend choices initial prefix future id store:
 DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial prefix id store ->DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial(prefix++future)id store.
Proof.
 move=>[before[after[states[root[Whole[Length[Run[Root Source]]]]]]]].
 exists before,(after++future),states,root.
 split;first by rewrite Whole catA. exact(conj Length(conj Run(conj Root Source))).
Qed.
Lemma reached_view choices initial whole id source:
 DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole id source ->
 exists prefix future previous inputs states,
 exists view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle id)previous inputs states,
 whole=prefix++future /\size prefix=id.+1 /\
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num prefix initial=Some states /\source=ActualRegisterLane.ActualRegisterLane.lane_store view.
Proof.
 move=>[prefix[future[states[root[Whole[Length[Run[Root Source]]]]]]]].
 have[before[sample[previous[Split[Before[Prefix Evaluate]]]]]]:=FetchJointReachedPrefix.FetchJointReachedPrefix.split_last choices prefix initial states id Length Run.
 have[view _]:=ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view _ _ _ _ _ Evaluate.
 have Equal:root=ActualFlatEdgeView.ActualFlatEdgeView.view_state view.
 { have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite Root in Other. inversion Other. reflexivity. }
 subst root. exists prefix,future,previous,sample,states,view.
 exact(conj Whole(conj Length(conj Run Source))).
Qed.
(* The decoder queue capture is recovered from the exact initialized prefix
   ending at this issue edge. Its reached witness is obtained from that SAME
   queue history, rather than attaching another existential event by its id. *)
Theorem issue_enqueue_same_prefix choices reset_sample initial whole owner issue:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole owner issue ->is_zero(Store.acc 8324%num issue)=false ->
 exists enqueue source,
 enqueue<owner /\DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole enqueue source /\
 Store.acc 8141%num issue=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 3387%num source) /\
 Store.acc 8140%num issue=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 3386%num source) /\
 Store.acc 8108%num issue=LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 3354%num source).
Proof.
 move=>Initialize Reached Issue.
 have[prefix[future[previous[inputs[states[view[Whole[Length[Run Same]]]]]]]]]:=reached_view choices initial whole owner issue Reached.
 destruct prefix as[|sample samples];first discriminate Length.
 have[origins[History Sources]]:=FrontendPCExactPrefixHistory.FrontendPCExactPrefixHistory.Queue.exact_prefix choices reset_sample initial sample samples states owner Initialize Run Length.
 have Active:is_zero(Store.acc 8324%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite -Same.
 have[enqueue[second[source[At[Earlier Capture]]]]]:=DUTQueueIssueOrigin.DUTQueueIssueOrigin.issue_has_input_capture choices owner previous inputs states origins view History Active.
 have First:=DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.capture_is_first _ _ _ _ Capture. subst second.
 have Reach:=Sources _ enqueue false source At.
 have All:DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole enqueue source.
 { rewrite Whole. exact(reached_extend choices initial(sample::samples)future enqueue source Reach). }
 have PC:=DUTQueuePayloadOriginIssue.DUTQueuePayloadOriginIssue.history_issue_payload choices owner previous inputs states origins view 0 History(erefl true).
 have Prediction:=DUTQueuePredictionOriginIssue.DUTQueuePredictionOriginIssue.history_issue_payload choices owner previous inputs states origins view 0 History(erefl true).
 have Branch:=DUTQueueBranchIndexOriginIssue.DUTQueueBranchIndexOriginIssue.history_issue_payload choices owner previous inputs states origins view 0 History(erefl true).
 rewrite At in PC. rewrite At in Prediction. rewrite At in Branch.
 exists enqueue,source. split;first exact Earlier. split;first exact Capture. split;first exact All.
 rewrite Same. exact(conj PC(conj Prediction Branch)).
Qed.
(* Recover the frontend owner from the exact prefix at the actual enqueue.
   Both the pipeline entry and its source-reached certificate come from one
   frontend execution replay; decoder PC and word share that entry. *)
Theorem enqueue_frontend_same_prefix choices reset_sample initial whole enqueue source:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole enqueue source ->
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source ->
 exists frontend_id frontend_store,
 frontend_id<enqueue /\DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices frontend_id frontend_store /\
 DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole frontend_id frontend_store /\
 Store.acc 3387%num source=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num frontend_store) /\
 Store.acc 3386%num source=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51298%num frontend_store) /\
 Store.acc 3354%num source=LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 51296%num frontend_store).
Proof.
 move=>Initialize Reached Capture.
 have Selected:is_zero(Store.acc 3334%num source)=false.
 { destruct Capture as[old[oldinputs[oldstates[oldorigins[oldview[Old[Same[position[Bound Select]]]]]]]]].
   rewrite Same. exact(DUTQueueFrontendCapture.DUTQueueFrontendCapture.input0_selected _ _ _ Select). }
 have[prefix[future[previous[inputs[states[view[Whole[Length[Run Same]]]]]]]]]:=reached_view choices initial whole enqueue source Reached.
 destruct prefix as[|sample samples];first discriminate Length.
 have[origins[Queue QueueSources]]:=FrontendPCExactPrefixHistory.FrontendPCExactPrefixHistory.Queue.exact_prefix choices reset_sample initial sample samples states enqueue Initialize Run Length.
 have[entry[Pipeline PipelineSources]]:=FrontendPCExactPrefixHistory.FrontendPCExactPrefixHistory.Frontend.exact_prefix choices reset_sample initial sample samples states enqueue Initialize Run Length.
 have[root[Root[Pointers Invariant]]]:=DUTQueueOriginWrittenHistory.DUTQueueOriginWrittenHistory.history_written _ _ _ _ Queue.
 have Equal:root=ActualFlatEdgeView.ActualFlatEdgeView.view_state view.
 { have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite Root in Other. inversion Other. reflexivity. } subst root.
 have[v0[v1[r0[r1[flush[Input[Output Rest]]]]]]]:=DUTQueuePointerCanonicalStep.DUTQueuePointerCanonicalStep.actual_control _ _ _ _ _ view Pointers.
 have Arb:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ 3334%num(Fuint 1)[::v0]Output ltac:(cbn[DUTQueueEnqueueControl.DUTQueueEnqueueControl.targets List.In];tauto).
 have Valid:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ 2223%num(Fuint 1)[::v0]Input ltac:(cbn[DUTQueueEnqueueControl.DUTQueueEnqueueControl.frontier List.In];tauto).
 rewrite Same(proj2 Arb)in Selected. destruct v0;last discriminate Selected.
 have[Occupied Word]:=DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.history_correspondence _ _ _ _ Pipeline _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Route:=DUTFrontendPipelineInputRoute.DUTFrontendPipelineInputRoute.input_valid view.
 rewrite Occupied(proj2 Valid)in Route.
 destruct entry as[[frontend_id frontend_store]|];last discriminate Route.
 have[Earlier Event]:=DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.origin_has_capture _ _ _ _ Pipeline _ _ Logic.eq_refl.
 have Reach:=PipelineSources frontend_id frontend_store Logic.eq_refl.
 have All:DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole frontend_id frontend_store.
 { rewrite Whole. exact(reached_extend choices initial(sample::samples)future frontend_id frontend_store Reach). }
 exists frontend_id,frontend_store. split;first exact Earlier. split;first exact Event. split;first exact All.
 rewrite Same.
 have[_[_[PC Prediction]]]:=FrontendCFPairOwner.FrontendCFPairOwner.same_entry_pair choices enqueue states _ previous inputs view frontend_id frontend_store Pipeline Logic.eq_refl.
 have[_[_ Branch]]:=FrontendBranchIndexOwnerHistory.FrontendBranchIndexOwnerHistory.same_entry_ibf_pc choices enqueue states _ previous inputs view frontend_id frontend_store Pipeline Logic.eq_refl.
 exact(conj PC(conj Prediction Branch)).
Qed.
Theorem recorded_owner_same_prefix choices reset_sample initial whole k states tokens stores owner issue:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.sources_reached choices initial whole stores ->
 stores owner=Some issue ->
 exists frontend_id frontend_store,
 frontend_id<owner /\DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices frontend_id frontend_store /\
 DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole frontend_id frontend_store /\
 Store.acc 8141%num issue=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num frontend_store) /\
 Store.acc 8140%num issue=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51298%num frontend_store) /\
 Store.acc 8108%num issue=LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 51296%num frontend_store).
Proof.
 move=>Initialize History Sources At.
 have[origins[Queue Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources choices k states tokens stores History.
 have[old[oldinputs[oldstates[oldorigins[oldview[Old[Same Active]]]]]]]:=Witness owner issue At.
 have[enqueue[source[Earlier[Capture[Reached[PC[Prediction Branch]]]]]]]:=issue_enqueue_same_prefix choices reset_sample initial whole owner issue Initialize(Sources owner issue At)Active.
 have[id[store[FrontEarlier[FrontCapture[FrontReached[FrontPC[FrontPrediction FrontBranch]]]]]]]:=enqueue_frontend_same_prefix choices reset_sample initial whole enqueue source Initialize Reached Capture.
 exists id,store. split;first exact(ltn_trans FrontEarlier Earlier). split;first exact FrontCapture. split;first exact FrontReached.
 split;first by rewrite PC FrontPC ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 split;first by rewrite Prediction FrontPrediction ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 by rewrite Branch FrontBranch ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem execute_owner_sources choices reset_sample initial sample samples final:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::samples)initial=Some final ->
 exists k tokens stores,
 EXFunctionHistory.EXFunctionHistory.origin_history choices k final tokens stores /\
 forall owner issue,stores owner=Some issue ->
 exists frontend_id frontend_store,
 frontend_id<owner /\DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices frontend_id frontend_store /\
 DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial(sample::samples)frontend_id frontend_store /\
 Store.acc 8141%num issue=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num frontend_store) /\
 Store.acc 8140%num issue=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51298%num frontend_store) /\
 Store.acc 8108%num issue=LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 51296%num frontend_store).
Proof.
 move=>Initialize Run.
 have[k[tokens[stores[History Sources]]]]:=EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.execute_nonempty choices reset_sample initial sample samples final Initialize Run.
 exists k,tokens,stores. split;first exact History. move=>owner issue At.
 exact(recorded_owner_same_prefix choices reset_sample initial(sample::samples)k final tokens stores owner issue Initialize History Sources At).
Qed.
Print Assumptions issue_enqueue_same_prefix.
Print Assumptions enqueue_frontend_same_prefix.
Print Assumptions recorded_owner_same_prefix.
Print Assumptions execute_owner_sources.
End FrontendCFBranchIndexSourcePrefix.
