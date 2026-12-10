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
From NutProof Require IMPCExecutionChainTransport IMPCActualLiveMaterialization IMPCActualNormalLiveStep IMPCPlainCursorNoCapture IMPCExpectedCursorQuietStep.
From NutProof Require IMPCExecutionNormalTransition.
Module IMPCExecutionQuietWitness.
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
 is_zero(Store.acc 1343%num(Debt.point_store choices before))=true ->
 is_zero(Store.acc 47254%num(Debt.point_store choices before))=true ->
 is_zero(Store.acc 47215%num(Debt.point_store choices before))=true ->
 E.retire_owner choices before=None ->exists next:IMPCExecutionCoupledState.IMPCExecutionCoupledState.coupled choices initial whole after,NT.step choices initial whole before after old next.
Proof.
 move=>Init Domain Run Link Eval Core AfterCore Top NoRedirect Reset Flush NoCapture Retire.
 pose oldjoint:=IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint _ _ _ _ old. pose oldledger:=IMPCExecutionCoupledState.IMPCExecutionCoupledState.ledger _ _ _ _ old.
 have Clear:=IMIdleWaitingCursor.IMIdleWaitingCursor.clear_cancel choices before Reset Flush.
 have Quiet:=W.advance choices initial whole before before after records(W.same choices initial whole before)Run Link Eval Reset Flush NoCapture.
 have Safe:=Debt.waiting_safe choices initial whole before after Quiet.
 have[c1[r1[q1[p1[claim1[AfterTrace[Realized[Cursor Plain]]]]]]]]:=IMPCPlainCursorNoCapture.IMPCPlainCursorNoCapture.actual_step choices reset_sample initial whole before after records(K.cache _ _ _ _ _ oldjoint)(K.relay _ _ _ _ _ oldjoint)(K.physical_q _ _ _ _ _ oldjoint)(K.physical_seed _ _ _ _ _ oldjoint)(K.pending _ _ _ _ _ oldjoint)(K.cursor _ _ _ _ _ oldjoint)Init Domain Run(K.physical_history _ _ _ _ _ oldjoint)Link(IMPCExecutionCoupledState.IMPCExecutionCoupledState.cursor_plain _ _ _ _ old)(K.cursor_source _ _ _ _ _ oldjoint)Clear NoCapture.
 have NextFlow:=G.step choices initial whole before after _ _ _ _ _ _(K.frontend_history _ _ _ _ _ oldjoint)Link Eval.
 have Project:=IMPCActualNormalLiveStep.IMPCActualNormalLiveStep.actual_projection choices initial whole before after records _ _ _ _ _ _(K.cells _ _ _ _ _ oldjoint)(Gen.pending_causes oldledger)Run(K.frontend_history _ _ _ _ _ oldjoint)Link Eval Core Top NoRedirect(K.live_complete _ _ _ _ _ oldjoint).
 rewrite/IMPCActualNormalLiveStep.IMPCActualNormalLiveStep.logical/IMPCActualNormalLiveStep.IMPCActualNormalLiveStep.retired_count Retire NoCapture drop0 cats0 in Project.
 have Raw:forall c,List.In c(K.cells _ _ _ _ _ oldjoint) ->forall cause,List.In cause(J.cell_causes c) ->J.raw_sources choices initial whole cause.
 { move=>c Member. have[_[_[_[_ Raw]]]]:=K.live_sources _ _ _ _ _ oldjoint c Member. exact Raw. }
 have[cells[Projection[Bindings[Order[WB[EX[Labels Align]]]]]]]:=IMPCActualLiveMaterialization.IMPCActualLiveMaterialization.actual_cells choices initial whole after _ _ _ _ _ _(Gen.capture_causes oldledger)(K.cells _ _ _ _ _ oldjoint)NextFlow Project(IMPCExecutionCoupledState.IMPCExecutionCoupledState.cell_labels _ _ _ _ old)Raw.
 pose newledger:=Gen.advance(P.cycle choices before)(Debt.point_store choices before)oldledger.
 have CapFalse:Gen.capturingb(Debt.point_store choices before)=false by rewrite/Gen.capturingb Reset Flush NoCapture.
 have Index:Gen.capture_causes newledger=Gen.capture_causes oldledger by rewrite/newledger/Gen.advance Clear CapFalse.
 have Pending:Gen.pending_causes newledger=Gen.pending_causes oldledger by rewrite/newledger/Gen.advance Clear CapFalse.
 have Advance:E.advance choices before after(K.expected _ _ _ _ _ oldjoint)(K.last_retired _ _ _ _ _ oldjoint)=(K.expected _ _ _ _ _ oldjoint,K.last_retired _ _ _ _ _ oldjoint) by rewrite/E.advance AfterCore Retire.
 have Replay:=E.next choices initial whole before after _ _ records(K.actual_effect_replay _ _ _ _ _ oldjoint)Run Link Eval.
 rewrite Advance /= in Replay.
 have Reference:=IMPCExpectedCursorQuietStep.IMPCExpectedCursorQuietStep.actual_bubble choices initial whole before after records(K.expected _ _ _ _ _ oldjoint)(K.last_retired _ _ _ _ _ oldjoint)Run Link Eval(K.expected_reference _ _ _ _ _ oldjoint)AfterCore Retire.
 rewrite Advance /= in Reference.
 have CellActual:forall c,List.In c cells ->forall cause,List.In cause(J.cell_causes c) ->K.cell_origin(IMPCReceiptCausalProvenance.IMPCReceiptCausalProvenance.instance choices initial whole after)c cause.
 { exact(IMPCExecutionChainTransport.IMPCExecutionChainTransport.all_payload
   (fun c=>forall cause,List.In cause(J.cell_causes c) ->K.cell_origin(IMPCReceiptCausalProvenance.IMPCReceiptCausalProvenance.instance choices initial whole after)c cause)
   (K.cells _ _ _ _ _ oldjoint)cells
   (fun a b Same Actual=>IMPCExecutionChainTransport.IMPCExecutionChainTransport.causes_payload choices initial whole after after a b Same Actual)
   Align(K.cell_causes_actual _ _ _ _ _ oldjoint)). }

 have PendingActual:forall cause,List.In cause(Gen.pending_causes oldledger) ->exists expected,IMPCActualCausalRoutes.IMPCActualCausalRoutes.pending choices initial whole after expected(J.next_cf_pc claim1)cause.
 { move=>cause Member. have[expected Fact]:=IMPCExecutionCoupledState.IMPCExecutionCoupledState.pending_realizes _ _ _ _ old cause Member.
   exists expected. rewrite Cursor. exact(IMPCActualCausalRoutes.IMPCActualCausalRoutes.pending_transport choices initial whole before after expected _ cause Fact Safe). }
 have CursorActual:forall cause,List.In cause(Gen.pending_causes oldledger) ->K.pending_origin(IMPCReceiptCausalProvenance.IMPCReceiptCausalProvenance.instance choices initial whole after)cause.
 { move=>cause Member. have[expected Fact]:=PendingActual cause Member.
   exists expected,(J.next_cf_pc claim1). exact(IMPCReceiptLedgerLift.IMPCReceiptLedgerLift.pending_lift choices initial whole after expected _ cause Fact). }
 have Chain:K.cells_from(IMPCReceiptCausalProvenance.IMPCReceiptCausalProvenance.instance choices initial whole after)(K.expected _ _ _ _ _ oldjoint)cells(J.next_cf_pc claim1)(Gen.pending_causes oldledger).
 { rewrite Cursor. apply(IMPCExecutionChainTransport.IMPCExecutionChainTransport.payload_chain choices initial whole after _ _ cells _ _ Align).
   apply(IMPCExecutionChainTransport.IMPCExecutionChainTransport.execution_quiet choices initial whole before after _ _ _ _ Quiet).
   have OldChain:=K.captured_pc_chain _ _ _ _ _ oldjoint Core.
   rewrite(IMPCExecutionCoupledState.IMPCExecutionCoupledState.pending_labels _ _ _ _ old)in OldChain. exact OldChain. }
 pose nextjoint:={|K.expected:=K.expected _ _ _ _ _ oldjoint;K.last_retired:=K.last_retired _ _ _ _ _ oldjoint;
 K.actual_effect_replay:=Replay;K.expected_reference:=Reference;K.cache:=c1;K.relay:=r1;K.physical_q:=q1;
 K.physical_seed:=K.physical_seed _ _ _ _ _ oldjoint;K.pending:=p1;K.physical_history:=AfterTrace;
 K.frontend_history:=NextFlow;K.cells:=cells;K.cursor:=claim1;K.live_complete:=Projection;K.live_sources:=Bindings;
 K.live_order:=Order;K.writeback_source:=WB;K.execute_source:=EX;K.cursor_source:=Realized;
 K.cell_causes_actual:=CellActual;K.cursor_causes:=Gen.pending_causes oldledger;K.cursor_causes_actual:=CursorActual;
 K.captured_pc_chain:=fun _=>Chain|}.
 unshelve refine(ex_intro _ {|IMPCExecutionCoupledState.IMPCExecutionCoupledState.ledger:=newledger;IMPCExecutionCoupledState.IMPCExecutionCoupledState.generated:=Gen.next choices initial whole before after oldledger records(IMPCExecutionCoupledState.IMPCExecutionCoupledState.generated _ _ _ _ old)Run Link Eval;IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint:=nextjoint;IMPCExecutionCoupledState.IMPCExecutionCoupledState.cursor_plain:=Plain|} _).

 - move=>c Member. rewrite Index. exact(Labels c Member).
 - exact(Logic.eq_sym Pending).
 - rewrite Pending. exact PendingActual.
 - change(IMPCExecutionCoupledState.IMPCExecutionCoupledState.physical_suffix choices initial whole after cells(J.next_cf_pc claim1)(Gen.pending_causes newledger)).
   rewrite Pending Cursor. apply(IMPCExecutionChainTransport.IMPCExecutionChainTransport.suffix_payload choices initial whole after _ cells _ _ Align).
   exact(IMPCExecutionChainTransport.IMPCExecutionChainTransport.suffix_quiet choices initial whole before after _ _ _ Quiet(IMPCExecutionCoupledState.IMPCExecutionCoupledState.suffix _ _ _ _ old)).
 - change(IMPCActualSuccessorLedger.IMPCActualSuccessorLedger.chain choices initial whole after cells(J.next_cf_pc claim1)(Gen.pending_causes newledger)).
   rewrite Pending Cursor. apply(IMPCActualPayloadTransport.IMPCActualPayloadTransport.successor_chain choices initial whole after _ cells _ _ Align).
   exact(IMPCActualSuccessorLedger.IMPCActualSuccessorLedger.quiet_chain choices initial whole before after _ _ _ Safe(IMPCExecutionCoupledState.IMPCExecutionCoupledState.successors _ _ _ _ old)).
 - constructor.
   + rewrite/NT.cells/IMPCActualNormalLiveStep.IMPCActualNormalLiveStep.logical/IMPCActualNormalLiveStep.IMPCActualNormalLiveStep.retired_count Retire NoCapture drop0 cats0. exact Align.
   + reflexivity.
   + exact(Logic.eq_sym Advance).
   + move=>_. exact Cursor.
Qed.
Print Assumptions actual_step.
End IMPCExecutionQuietWitness.
