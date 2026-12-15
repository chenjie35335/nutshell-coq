From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FrontendPCExactPrefixHistory DUTFrontendPipelineExecution
 DUTQueueOriginView DUTQueueIssueOrigin DUTQueueNoSecondCapture DUTQueueFrontendCapture
 DUTQueueOriginWrittenHistory DUTQueuePointerCanonicalStep DUTQueueHeadActual DUTQueueEnqueueControl
 DUTFrontendPipelineInputRoute DUTFrontendPipelineHistory DUTFrontendPipelineWitness
 DUTQueueFUFunctionOriginIssue DUTQueuePacketOriginHistory ParameterizedRFTransitionCone
 ActualFlatEdgeView ActualRegisterLane EXMemoryRequestPipelineExecution DUTIMCLegalCSRNonwrite
 FrontendIMCLegalInstructionDomain EXFunctionHistory EXFunctionHistoryRaw EXFunctionJointHistory
 EXTokenHistoryValidity EXFunctionPacketOrigin CheckerIssueStoreOrigin LoadSynchronizedReceiptExecution
 EXMemoryRequestPipelineTrace EXMemoryRequestPipelineOwner.
Module IMCExceptionInstructionRun.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.

(* A reached queue capture and its replay share the very same final state.
   Compare roots directly to obtain the actual word, without a PC witness. *)
Theorem captured_word_imc choices reset_sample initial whole enqueue source :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
   1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole enqueue source ->
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word (Store.acc 3388%num source).
Proof.
 move=>Initialize Domain Reached Capture.
 have Selected:is_zero(Store.acc 3334%num source)=false.
 { destruct Capture as[old[oldinputs[oldstates[oldorigins[oldview[Old[Same[position[Bound Select]]]]]]]]].
   rewrite Same. exact(DUTQueueFrontendCapture.DUTQueueFrontendCapture.input0_selected _ _ _ Select). }
 destruct Reached as[prefix[future[states[root[Whole[Length[Run[Root Source]]]]]]]].
 destruct prefix as[|sample samples];first discriminate Length.
 have[origins[Queue _]]:=FrontendPCExactPrefixHistory.FrontendPCExactPrefixHistory.Queue.exact_prefix choices reset_sample initial sample samples states enqueue Initialize Run Length.
 have[previous[inputs[view _]]]:=DUTQueueOriginView.DUTQueueOriginView.history_view _ _ _ _ Queue.
 have Same:source=ActualRegisterLane.ActualRegisterLane.lane_store view.
 { have Actual:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite Root in Actual. injection Actual as Equal. subst root. exact Source. }
 have[entry[Pipeline PipelineSources]]:=FrontendPCExactPrefixHistory.FrontendPCExactPrefixHistory.Frontend.exact_prefix choices reset_sample initial sample samples states enqueue Initialize Run Length.
 have[other[Other[Pointers Invariant]]]:=DUTQueueOriginWrittenHistory.DUTQueueOriginWrittenHistory.history_written _ _ _ _ Queue.
 have Equal:other=ActualFlatEdgeView.ActualFlatEdgeView.view_state view.
 { have Actual:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite Other in Actual. inversion Actual. reflexivity. } subst other.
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
 { rewrite Whole. exact(EXMemoryRequestPipelineExecution.EXMemoryRequestPipelineExecution.reached_extend
      choices initial (sample::samples) future frontend_id frontend_store Reach). }
 have Allowed:=FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.captured_imc
   choices initial whole frontend_id frontend_store Domain All Event.
 rewrite Same (DUTFrontendPipelineInputRoute.DUTFrontendPipelineInputRoute.input_word view)
   (Word _ _ Logic.eq_refl) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 exact(proj2(FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word_fit64 _) Allowed).
Qed.

(* Only field 0 of the dequeued packet is propagated. Active and Reached
   are projections of the same trace for the recorded EX issue. *)
Theorem issued_word_imc choices reset_sample initial whole owner issue :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
  1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole owner issue ->
 is_zero(Store.acc 8324%num issue)=false ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 8378%num issue).
Proof.
 move=>Initialize Domain [prefix[future[states[root[Whole[Length[Run[Root Source]]]]]]]] Active.
 destruct prefix as[|sample samples];first discriminate Length.
 have[origins[History Sources]]:=FrontendPCExactPrefixHistory.FrontendPCExactPrefixHistory.Queue.exact_prefix choices reset_sample initial sample samples states owner Initialize Run Length.
 have[previous[inputs[view _]]]:=DUTQueueOriginView.DUTQueueOriginView.history_view _ _ _ _ History.
 have Same:issue=ActualRegisterLane.ActualRegisterLane.lane_store view.
 { have Actual:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite Root in Actual. injection Actual as Equal. subst root. exact Source. }
 rewrite Same in Active |- *.
 have[slot[Bound[Index[Word _]]]]:=DUTQueueFUFunctionOriginIssue.DUTQueueFUFunctionOriginIssue.same_origin_instruction_function_fu choices owner previous inputs states origins view History.
 have Tail:to_nat(Store.acc 312%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=slot by rewrite Index;exact(@to_nat_from_nat_bounded 2 slot Bound).
 have[id[second[source[At[Earlier Capture]]]]]:=DUTQueueIssueOrigin.DUTQueueIssueOrigin.issue_has_input_capture choices owner previous inputs states origins view History Active.
 rewrite Tail in At.
 have First:=DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.capture_is_first _ _ _ _ Capture. subst second.
 have Reach:=Sources slot id false source At.
 have All:DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole id source.
 { rewrite Whole. exact(EXMemoryRequestPipelineExecution.EXMemoryRequestPipelineExecution.reached_extend
      choices initial (sample::samples) future id source Reach). }
 have Allowed:=captured_word_imc choices reset_sample initial whole id source Initialize Domain All Capture.
 have Transport:Store.acc 8378%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num source) by rewrite Word At.
 rewrite Transport. exact(proj2(FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word_fit64 _) Allowed).
Qed.

(* Instruction-only projections from FrontendIMCLegalOwnerExecution. *)
Definition recorded_imc(stores:nat->option Store.t):Prop:=
 forall owner issue,stores owner=Some issue ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 8378%num issue).
Lemma imc_checker_word word:
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.checker_word word)<->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word word.
Proof.
 unfold EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.checker_word.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low -(@low_as_extract 32 _ Logic.eq_refl)
 !(low_low _ (leqnn 32))(low_low _ (Logic.eq_refl true:32<=64)).
 exact(FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word_low32 word).
Qed.
Theorem ex_owner_imc choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)owner:
 recorded_imc stores ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Recorded Slot.
 have[issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store choices k states tokens stores History owner Slot.
 have[words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have[EX _]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Word:=EX owner Slot. rewrite(Projection owner)At in Word. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Word.
 rewrite Word. exact(proj2(FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word_fit64 _)(Recorded owner issue At)).
Qed.
Theorem checker_owner_imc choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)owner:
 recorded_imc stores ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Recorded Slot.
 have[issue At]:=CheckerIssueStoreOrigin.CheckerIssueStoreOrigin.checker_has_recorded_issue_store choices k states tokens stores History owner Slot.
 have[words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have[_[_ Checker]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Word:=Checker owner Slot. rewrite(Projection owner)At in Word. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Word.
 rewrite Word. exact(proj2(imc_checker_word _)(Recorded owner issue At)).
Qed.
Theorem all_valid_imc choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 recorded_imc stores ->
 (is_zero(Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) /\
 (is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>Recorded.
 have[EX[_ Checker]]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k states tokens
 (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k states tokens stores History)_(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 split.
 - move=>Valid. rewrite /EXWBCheckerTokenStep.EXWBCheckerTokenStep.active Valid in EX.
   case Slot:(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens)=>[owner|]in EX;last discriminate EX.
   exact(ex_owner_imc choices k states tokens stores History view owner Recorded Slot).
 - move=>Valid. rewrite /EXWBCheckerTokenStep.EXWBCheckerTokenStep.active Valid in Checker.
   case Slot:(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens)=>[owner|]in Checker;last discriminate Checker.
   exact(checker_owner_imc choices k states tokens stores History view owner Recorded Slot).
Qed.

(* A recorded issue is either new at this transition, or already covered
   by the induction hypothesis. Use the predecessor root on a new write. *)
Lemma trace_recorded_imc q choices reset_sample initial whole :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
  1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 forall k states tokens stores entry labels cache query output,
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole
   k states tokens stores entry labels cache query output -> recorded_imc stores.
Proof.
 move=>Init Domain k states tokens stores entry labels cache query output Trace.
 induction Trace as [initial_inputs k inputs states view Initialize Evaluate Reached
   |k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Trace IH Evaluate Reached].
 - move=>id issue At. discriminate At.
 - move=>id issue At. unfold EXFunctionHistory.EXFunctionHistory.record_issue in At.
   case Active:(is_zero(Store.acc 8324%num (lane_store v0))) in At;first exact(IH _ _ At).
   case Equal:(Nat.eqb id k) in At;last exact(IH _ _ At).
   injection At as Same. subst issue.
   have Source:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached
      _ _ _ _ _ _ _ _ _ _ _ _ _ Trace (view_state v0) (view_root v0).
   exact(issued_word_imc choices reset_sample initial whole k (lane_store v0)
     Init Domain Source Active).
Qed.
Theorem valid_imc_at_point choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 (is_zero(Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))) /\
 (is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))).
Proof.
 move=>Init Domain current records Execution.
 have Actual:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.actual_execution choices initial whole current records Execution.
 have Trace:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace
   MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole
   (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)
   (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)
   (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)
   (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)
   (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)
   (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)
   (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)
   (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)
   (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices current)
   (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)
   (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)
   (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current) Actual.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ Trace.
 have History:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 apply(all_valid_imc _ _ _ _ _ History (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
 exact(trace_recorded_imc _ choices reset_sample initial whole Init Domain _ _ _ _ _ _ _ _ _ Trace).
Qed.
Print Assumptions trace_recorded_imc.
Print Assumptions captured_word_imc.
Print Assumptions issued_word_imc.
Print Assumptions valid_imc_at_point.
(* The trace already carries the EX origin history required by actual_nonwrite. *)
Theorem actual_nonwrite choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 (is_zero(Store.acc 41543%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true \/
 Store.acc 41539%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 7 0).
Proof.
 move=>Init Domain current records Execution.
 have Actual:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.actual_execution choices initial whole current records Execution.
 have Trace:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace
   MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole
   (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)
   (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)
   (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)
   (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)
   (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)
   (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)
   (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)
   (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)
   (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices current)
   (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)
   (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)
   (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current) Actual.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ Trace.
 have History:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have[ValidIM _]:=valid_imc_at_point choices reset_sample initial whole Init Domain current records Execution.
 exact(DUTIMCLegalCSRNonwrite.DUTIMCLegalCSRNonwrite.actual_nonwrite choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)History ValidIM).
Qed.
Print Assumptions actual_nonwrite.
End IMCExceptionInstructionRun.
