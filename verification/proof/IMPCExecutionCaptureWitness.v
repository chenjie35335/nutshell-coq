From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCExpectedCursorLedger IMFetchActivePendingHistory IMFetchRequestSourceList FetchRequestSourceChainMath FrontendDecoderOwnerLedger IMCFNoCaptureSpan IMWeakPCFrontier IMNoExceptionExecutionDomain.
From NutProof Require IMPCJointInvariantDraft.
From NutProof Require IMPCJointHeadInterface.
From NutProof Require IMPCJointInvariantV2 IMIdleOddAnchorSpan IMRedirectCursorStep IMPCJointSchema IMWait2RequestAnchorSpan IMExtraSixRequestFirstCF IMNoExceptionActualPoint IMIdleWaitingCursor.
From NutProof Require IMPCConcreteCausalLedger.
From NutProof Require IMPCGeneratedCausalLedger IMPCGeneratedRouteSound IMEffectiveSixWait2BirthSound.
From NutProof Require IMPCActualCausalRoutes.
From NutProof Require IMPCActualSuccessorLedger.
From NutProof Require IMPCReceiptCausalProvenance IMPCActualPayloadTransport IMPCExecutionCoupledState.
From NutProof Require IMPCExecutionChainTransport IMPCActualLiveMaterialization IMPCActualNormalLiveStep IMPCActualCaptureDispatcher IMPCExecutionCaptureChain IMPCActualCaptureChain IMPCLogicalRawSources IMPCRealizedCursorCapture IMPCExpectedCursorQuietStep.
From NutProof Require IMPCExecutionNormalTransition.
Module IMPCExecutionCaptureWitness.
Module NT:=IMPCExecutionNormalTransition.IMPCExecutionNormalTransition.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Import J.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module L:=IMFetchRequestSourceList.IMFetchRequestSourceList.
Module M:=FetchRequestSourceChainMath.FetchRequestSourceChainMath.
Module F:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
Module Reach:=DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.
Module Width:=IMWeakPCFrontier.IMWeakPCFrontier.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module PH:=DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.
Module O:=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.

Module K:=IMPCJointSchema.IMPCJointSchema.
Module W:=IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.
Module Path:=IMWait2RequestAnchorSpan.IMWait2RequestAnchorSpan.
Module Cancel:=IMFetchActivePendingStep.IMFetchActivePendingStep.
Module Debt:=IMPCConcreteCausalLedger.IMPCConcreteCausalLedger.
Module Gen:=IMPCGeneratedCausalLedger.IMPCGeneratedCausalLedger.
Module Front:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Definition origin(c:J.cell):PH.origin:=Some(J.capture_id c,J.capture_store c).
Theorem actual_step choices reset_sample initial whole before after records(old:IMPCExecutionCoupledState.IMPCExecutionCoupledState.coupled choices initial whole before):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 Front.domain choices initial whole ->S.execution choices initial whole before records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 is_zero(Store.acc 1297%num(Debt.point_store choices before))=true ->
 is_zero(Store.acc 1297%num(Debt.point_store choices after))=true ->
 is_zero(Store.acc 2%num(Debt.point_store choices before))=true ->
 is_zero(Store.acc 46584%num(Debt.point_store choices before))=true ->
 F.capturing(Debt.point_store choices before) ->E.retire_owner choices before=None ->
 exists next:IMPCExecutionCoupledState.IMPCExecutionCoupledState.coupled choices initial whole after,NT.step choices initial whole before after old next.
Proof.
 move=>Init Domain Run Link Eval Core AfterCore Top NoRedirect Capture Retire.
 have[Reset[Flush Valid]]:=Capture.
 pose oldjoint:=IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint _ _ _ _ old. pose oldledger:=IMPCExecutionCoupledState.IMPCExecutionCoupledState.ledger _ _ _ _ old.
 have Clear:=IMIdleWaitingCursor.IMIdleWaitingCursor.clear_cancel choices before Reset Flush.
 have PC:=IMPCRealizedCursorCapture.IMPCRealizedCursorCapture.actual_pc choices reset_sample initial whole before records(K.cache _ _ _ _ _ oldjoint)(K.relay _ _ _ _ _ oldjoint)(K.physical_q _ _ _ _ _ oldjoint)(K.physical_seed _ _ _ _ _ oldjoint)(K.pending _ _ _ _ _ oldjoint)(K.cursor _ _ _ _ _ oldjoint)Init Domain Run(K.physical_history _ _ _ _ _ oldjoint)(K.cursor_source _ _ _ _ _ oldjoint)Capture.
 have[c1[r1[q1[p1[claim1[Plain[AfterTrace[Realized[Plan[TailNew PendingNew]]]]]]]]]]:=IMPCActualCaptureDispatcher.IMPCActualCaptureDispatcher.actual_step choices reset_sample initial whole before after records oldledger(K.cache _ _ _ _ _ oldjoint)(K.relay _ _ _ _ _ oldjoint)(K.physical_q _ _ _ _ _ oldjoint)(K.physical_seed _ _ _ _ _ oldjoint)(K.pending _ _ _ _ _ oldjoint)(K.cursor _ _ _ _ _ oldjoint)Init Domain(IMPCExecutionCoupledState.IMPCExecutionCoupledState.generated _ _ _ _ old)Run(K.physical_history _ _ _ _ _ oldjoint)(K.cursor_source _ _ _ _ _ oldjoint)Link Capture.
 pose fresh:=J.CFCell(P.cycle choices before)(Debt.point_store choices before)J.Buffered(Gen.pending_causes oldledger).
 pose logicalcells:=K.cells _ _ _ _ _ oldjoint++[::fresh].
 pose newledger:=Gen.advance(P.cycle choices before)(Debt.point_store choices before)oldledger.
 have CapTrue:Gen.capturingb(Debt.point_store choices before)=true by rewrite/Gen.capturingb Reset Flush Valid.
 have Pending:Gen.pending_causes newledger=IMPCActualCaptureOutcome.IMPCActualCaptureOutcome.born choices before oldledger by rewrite/newledger/Gen.advance Clear CapTrue.
 have NextFlow:=G.step choices initial whole before after _ _ _ _ _ _(K.frontend_history _ _ _ _ _ oldjoint)Link Eval.
 have Project:=IMPCActualNormalLiveStep.IMPCActualNormalLiveStep.actual_projection choices initial whole before after records _ _ _ _ _ _(K.cells _ _ _ _ _ oldjoint)(Gen.pending_causes oldledger)Run(K.frontend_history _ _ _ _ _ oldjoint)Link Eval Core Top NoRedirect(K.live_complete _ _ _ _ _ oldjoint).
 rewrite/IMPCActualNormalLiveStep.IMPCActualNormalLiveStep.logical/IMPCActualNormalLiveStep.IMPCActualNormalLiveStep.retired_count Retire Valid drop0 in Project.
 have Age:forall c,List.In c(K.cells _ _ _ _ _ oldjoint) ->Nat.lt(J.capture_id c)(P.cycle choices before).
 { move=>c Member. have[_[_[Bound _]]]:=K.live_sources _ _ _ _ _ oldjoint c Member. exact Bound. }
 have LogicalLabels:=IMPCActualNormalLiveStep.IMPCActualNormalLiveStep.actual_labels choices before(K.cells _ _ _ _ _ oldjoint)oldledger Age(IMPCExecutionCoupledState.IMPCExecutionCoupledState.cell_labels _ _ _ _ old)Clear Reset Flush.
 rewrite/IMPCActualNormalLiveStep.IMPCActualNormalLiveStep.logical/IMPCActualNormalLiveStep.IMPCActualNormalLiveStep.retired_count Retire Valid drop0 in LogicalLabels.
 have PendingBefore:forall cause,List.In cause(Gen.pending_causes oldledger) ->exists expected cursor,IMPCActualCausalRoutes.IMPCActualCausalRoutes.pending choices initial whole before expected cursor cause.
 { move=>cause Member. have[expected Fact]:=IMPCExecutionCoupledState.IMPCExecutionCoupledState.pending_realizes _ _ _ _ old cause Member. exists expected,(J.next_cf_pc(K.cursor _ _ _ _ _ oldjoint)). exact Fact. }
 have Raw:=IMPCLogicalRawSources.IMPCLogicalRawSources.actual_logical_sources choices initial whole before _ (K.cells _ _ _ _ _ oldjoint)(Gen.pending_causes oldledger)(K.live_sources _ _ _ _ _ oldjoint)PendingBefore.
 rewrite/IMPCActualNormalLiveStep.IMPCActualNormalLiveStep.logical/IMPCActualNormalLiveStep.IMPCActualNormalLiveStep.retired_count Retire Valid drop0 in Raw.
 have[cells[Projection[Bindings[Order[WB[EX[Labels Align]]]]]]]:=IMPCActualLiveMaterialization.IMPCActualLiveMaterialization.actual_cells choices initial whole after _ _ _ _ _ _(Gen.capture_causes newledger)logicalcells NextFlow Project LogicalLabels Raw.
 have Advance:E.advance choices before after(K.expected _ _ _ _ _ oldjoint)(K.last_retired _ _ _ _ _ oldjoint)=(K.expected _ _ _ _ _ oldjoint,K.last_retired _ _ _ _ _ oldjoint) by rewrite/E.advance AfterCore Retire.
 have Replay:=E.next choices initial whole before after _ _ records(K.actual_effect_replay _ _ _ _ _ oldjoint)Run Link Eval.
 rewrite Advance /= in Replay.
 have Reference:=IMPCExpectedCursorQuietStep.IMPCExpectedCursorQuietStep.actual_bubble choices initial whole before after records(K.expected _ _ _ _ _ oldjoint)(K.last_retired _ _ _ _ _ oldjoint)Run Link Eval(K.expected_reference _ _ _ _ _ oldjoint)AfterCore Retire.
 rewrite Advance /= in Reference.
 have LogicalActual:forall c,List.In c logicalcells ->forall cause,List.In cause(J.cell_causes c) ->K.cell_origin(IMPCReceiptCausalProvenance.IMPCReceiptCausalProvenance.instance choices initial whole after)c cause.
 { move=>c Member cause InCause. apply List.in_app_or in Member as[Old|New].
   - exact(K.cell_causes_actual _ _ _ _ _ oldjoint c Old cause InCause).
   - destruct New as[Same|Empty];last contradiction. subst c.
     have[expected Fact]:=IMPCExecutionCoupledState.IMPCExecutionCoupledState.pending_realizes _ _ _ _ old cause InCause.
     exists expected. apply IMPCReceiptLedgerLift.IMPCReceiptLedgerLift.cell_lift.
     exact(IMPCActualCausalRoutes.IMPCActualCausalRoutes.capture_transfer choices initial whole before records expected _ cause J.Buffered(Gen.pending_causes oldledger)Fact Run Capture PC). }
 have CellActual:forall c,List.In c cells ->forall cause,List.In cause(J.cell_causes c) ->K.cell_origin(IMPCReceiptCausalProvenance.IMPCReceiptCausalProvenance.instance choices initial whole after)c cause.
 { exact(IMPCExecutionChainTransport.IMPCExecutionChainTransport.all_payload(fun c=>forall cause,List.In cause(J.cell_causes c) ->K.cell_origin(IMPCReceiptCausalProvenance.IMPCReceiptCausalProvenance.instance choices initial whole after)c cause)logicalcells cells(fun a b Same Actual=>IMPCExecutionChainTransport.IMPCExecutionChainTransport.causes_payload choices initial whole after after a b Same Actual)Align LogicalActual). }
 have CursorActual:forall cause,List.In cause(IMPCActualCaptureOutcome.IMPCActualCaptureOutcome.born choices before oldledger) ->K.pending_origin(IMPCReceiptCausalProvenance.IMPCReceiptCausalProvenance.instance choices initial whole after)cause.
 { move=>cause Member. have[expected Fact]:=PendingNew cause Member. exists expected,(J.next_cf_pc claim1).
   exact(IMPCReceiptLedgerLift.IMPCReceiptLedgerLift.pending_lift choices initial whole after expected _ cause Fact). }
 have LogicalChain:K.cells_from(IMPCReceiptCausalProvenance.IMPCReceiptCausalProvenance.instance choices initial whole after)(K.expected _ _ _ _ _ oldjoint)logicalcells(J.next_cf_pc claim1)(IMPCActualCaptureOutcome.IMPCActualCaptureOutcome.born choices before oldledger).
 { apply(IMPCExecutionCaptureChain.IMPCExecutionCaptureChain.capture_append choices initial whole before after records _ _ _ _ _ _ Run Capture PC).
   - have OldChain:=K.captured_pc_chain _ _ _ _ _ oldjoint Core. rewrite(IMPCExecutionCoupledState.IMPCExecutionCoupledState.pending_labels _ _ _ _ old)in OldChain. exact OldChain.
   - exact(IMPCReceiptLedgerLift.IMPCReceiptLedgerLift.chain_lift choices initial whole after _ _ _ _ TailNew). }
 have Chain:=IMPCExecutionChainTransport.IMPCExecutionChainTransport.payload_chain choices initial whole after _ logicalcells cells _ _ Align LogicalChain.
 have LogicalSuccessors:=IMPCActualSuccessorLedger.IMPCActualSuccessorLedger.capture_append choices initial whole before after records(K.cells _ _ _ _ _ oldjoint)_ _ _ _ Run Capture PC(IMPCExecutionCoupledState.IMPCExecutionCoupledState.successors _ _ _ _ old)Plan.
 have Successors:=IMPCActualPayloadTransport.IMPCActualPayloadTransport.successor_chain choices initial whole after logicalcells cells _ _ Align LogicalSuccessors.
 have LogicalSuffix:IMPCExecutionCoupledState.IMPCExecutionCoupledState.physical_suffix choices initial whole after logicalcells(J.next_cf_pc claim1)(IMPCActualCaptureOutcome.IMPCActualCaptureOutcome.born choices before oldledger).
 { case Cells:(K.cells _ _ _ _ _ oldjoint)=>[|c rest].
   - rewrite/logicalcells Cells/IMPCExecutionCoupledState.IMPCExecutionCoupledState.physical_suffix /=. exact TailNew.
   - rewrite/logicalcells Cells/IMPCExecutionCoupledState.IMPCExecutionCoupledState.physical_suffix /=.
     have OldSuffix:=IMPCExecutionCoupledState.IMPCExecutionCoupledState.suffix _ _ _ _ old.
     change(IMPCExecutionCoupledState.IMPCExecutionCoupledState.physical_suffix choices initial whole before(K.cells _ _ _ _ _ oldjoint)(J.next_cf_pc(K.cursor _ _ _ _ _ oldjoint))(Gen.pending_causes oldledger))in OldSuffix.
     rewrite Cells/IMPCExecutionCoupledState.IMPCExecutionCoupledState.physical_suffix in OldSuffix.
     exact(IMPCActualCaptureChain.IMPCActualCaptureChain.capture_append choices initial whole before after records(J.cell_prediction c)rest _ _ _ _ Run Capture PC OldSuffix TailNew). }
 have Suffix:=IMPCExecutionChainTransport.IMPCExecutionChainTransport.suffix_payload choices initial whole after logicalcells cells _ _ Align LogicalSuffix.
 pose nextjoint:={|K.expected:=K.expected _ _ _ _ _ oldjoint;K.last_retired:=K.last_retired _ _ _ _ _ oldjoint;
 K.actual_effect_replay:=Replay;K.expected_reference:=Reference;K.cache:=c1;K.relay:=r1;K.physical_q:=q1;
 K.physical_seed:=K.physical_seed _ _ _ _ _ oldjoint;K.pending:=p1;K.physical_history:=AfterTrace;
 K.frontend_history:=NextFlow;K.cells:=cells;K.cursor:=claim1;K.live_complete:=Projection;K.live_sources:=Bindings;
 K.live_order:=Order;K.writeback_source:=WB;K.execute_source:=EX;K.cursor_source:=Realized;
 K.cell_causes_actual:=CellActual;K.cursor_causes:=IMPCActualCaptureOutcome.IMPCActualCaptureOutcome.born choices before oldledger;K.cursor_causes_actual:=CursorActual;
 K.captured_pc_chain:=fun _=>Chain|}.
 unshelve refine(ex_intro _ {|IMPCExecutionCoupledState.IMPCExecutionCoupledState.ledger:=newledger;IMPCExecutionCoupledState.IMPCExecutionCoupledState.generated:=Gen.next choices initial whole before after oldledger records(IMPCExecutionCoupledState.IMPCExecutionCoupledState.generated _ _ _ _ old)Run Link Eval;IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint:=nextjoint;IMPCExecutionCoupledState.IMPCExecutionCoupledState.cursor_plain:=Plain|} _).

 - exact Labels.
 - exact(Logic.eq_sym Pending).
 - rewrite Pending. exact PendingNew.
 - change(IMPCExecutionCoupledState.IMPCExecutionCoupledState.physical_suffix choices initial whole after cells(J.next_cf_pc claim1)(Gen.pending_causes newledger)). rewrite Pending. exact Suffix.
 - change(IMPCActualSuccessorLedger.IMPCActualSuccessorLedger.chain choices initial whole after cells(J.next_cf_pc claim1)(Gen.pending_causes newledger)). rewrite Pending. exact Successors.
 - constructor.
   + rewrite/NT.cells/IMPCActualNormalLiveStep.IMPCActualNormalLiveStep.logical/IMPCActualNormalLiveStep.IMPCActualNormalLiveStep.retired_count Retire Valid drop0. exact Align.
   + reflexivity.
   + exact(Logic.eq_sym Advance).
   + move=>NoCapture. by rewrite Valid in NoCapture.
Qed.
Print Assumptions actual_step.
End IMPCExecutionCaptureWitness.
