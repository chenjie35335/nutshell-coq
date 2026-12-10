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
From NutProof Require IMPCPlainCursorRetirement IMPCNetExpectedCursorStep IMPCSchemaHeadView.
From NutProof Require IMPCExecutionRetirementHead.
From NutProof Require IMPCExecutionNormalTransition.
Module IMPCExecutionNetRetireQuietWitness.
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
Module EC:=IMPCExecutionCoupledState.IMPCExecutionCoupledState.
Module AR:=IMPCActualCausalRoutes.IMPCActualCausalRoutes.
Module SL:=IMPCActualSuccessorLedger.IMPCActualSuccessorLedger.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Module RF:=RFPhaseCorrespondence.RFPhaseCorrespondence.
Theorem actual_from_head choices inputs initial before after records(old:IMPCExecutionCoupledState.IMPCExecutionCoupledState.coupled choices initial (Prefix.samples inputs) before) owner receipt retired rest:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial (Prefix.samples inputs) ->S.execution choices initial (Prefix.samples inputs) before records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial (Prefix.samples inputs) before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 is_zero(Store.acc 1297%num(Debt.point_store choices before))=true ->
 is_zero(Store.acc 1297%num(Debt.point_store choices after))=true ->
 is_zero(Store.acc 2%num(Debt.point_store choices before))=true ->
 is_zero(Store.acc 46584%num(Debt.point_store choices before))=true ->
 is_zero(Store.acc 1343%num(Debt.point_store choices before))=true ->
 is_zero(Store.acc 47254%num(Debt.point_store choices before))=true ->
 is_zero(Store.acc 47215%num(Debt.point_store choices before))=true ->
 E.retire_owner choices before=Some owner ->E.actual_receipt choices before owner=Some receipt ->
 K.cells _ _ _ _ _ (EC.joint _ _ _ _ old)=retired::rest ->
 K.owners _ _ _ _ _ (EC.joint _ _ _ _ old) owner=Some(J.capture_id retired,J.capture_store retired) ->
 low 39(Store.acc 7919%num(Debt.point_store choices before))=J.cell_pc retired ->
 (forall c rest owner,K.cells _ _ _ _ _ (EC.joint _ _ _ _ old)=c::rest ->J.cell_owner c=Some owner ->J.wb_observed choices initial(Prefix.samples inputs)before owner ->J.cell_pc c=low 39(K.expected _ _ _ _ _ (EC.joint _ _ _ _ old))) ->
 (is_zero(Store.acc 1297%num(Debt.point_store choices before))=true ->RF.state_relation(V.view_state(P.actual choices before))) ->exists next:IMPCExecutionCoupledState.IMPCExecutionCoupledState.coupled choices initial (Prefix.samples inputs) after,NT.step choices initial (Prefix.samples inputs) before after old next.
Proof.
 move=>Init Domain Run Link Eval Core AfterCore Top NoRedirect Reset Flush NoCapture Retire Receipt Shape Source OwnerPC Good Bank.
 pose oldjoint:=IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint _ _ _ _ old. pose oldledger:=IMPCExecutionCoupledState.IMPCExecutionCoupledState.ledger _ _ _ _ old.
 have Clear:=IMIdleWaitingCursor.IMIdleWaitingCursor.clear_cancel choices before Reset Flush.
 have Quiet:=W.advance choices initial (Prefix.samples inputs) before before after records(W.same choices initial (Prefix.samples inputs) before)Run Link Eval Reset Flush NoCapture.
 have Safe:=Debt.waiting_safe choices initial (Prefix.samples inputs) before after Quiet.
 have[c1[r1[q1[p1[claim1[AfterTrace[Realized[Cursor Plain]]]]]]]]:=IMPCPlainCursorNoCapture.IMPCPlainCursorNoCapture.actual_step choices (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(Prefix.samples inputs)) initial (Prefix.samples inputs) before after records(K.cache _ _ _ _ _ oldjoint)(K.relay _ _ _ _ _ oldjoint)(K.physical_q _ _ _ _ _ oldjoint)(K.physical_seed _ _ _ _ _ oldjoint)(K.pending _ _ _ _ _ oldjoint)(K.cursor _ _ _ _ _ oldjoint)Init (proj1 Domain) Run(K.physical_history _ _ _ _ _ oldjoint)Link(IMPCExecutionCoupledState.IMPCExecutionCoupledState.cursor_plain _ _ _ _ old)(K.cursor_source _ _ _ _ _ oldjoint)Clear NoCapture.
 have NextFlow:=G.step choices initial (Prefix.samples inputs) before after _ _ _ _ _ _(K.frontend_history _ _ _ _ _ oldjoint)Link Eval.
 have Project:=IMPCActualNormalLiveStep.IMPCActualNormalLiveStep.actual_projection choices initial (Prefix.samples inputs) before after records _ _ _ _ _ _(K.cells _ _ _ _ _ oldjoint)(Gen.pending_causes oldledger)Run(K.frontend_history _ _ _ _ _ oldjoint)Link Eval Core Top NoRedirect(K.live_complete _ _ _ _ _ oldjoint).
 rewrite/IMPCActualNormalLiveStep.IMPCActualNormalLiveStep.logical/IMPCActualNormalLiveStep.IMPCActualNormalLiveStep.retired_count Retire NoCapture Shape /= cats0 drop0 in Project.
 have InRest:forall c,List.In c rest ->List.In c(K.cells _ _ _ _ _ oldjoint).
 { move=>c Member. rewrite Shape. exact(or_intror Member). }
 have Raw:forall c,List.In c rest ->forall cause,List.In cause(J.cell_causes c) ->J.raw_sources choices initial(Prefix.samples inputs)cause.
 { move=>c Member. have[_[_[_[_ Raw]]]]:=K.live_sources _ _ _ _ _ oldjoint c(InRest c Member). exact Raw. }
 have RestLabels:forall c,List.In c rest ->J.cell_causes c=Gen.capture_causes oldledger(J.capture_id c).
 { move=>c Member. exact(EC.cell_labels _ _ _ _ old c(InRest c Member)). }
 have[cells[Projection[Bindings[Order[WB[EX[Labels Align]]]]]]]:=IMPCActualLiveMaterialization.IMPCActualLiveMaterialization.actual_cells choices initial(Prefix.samples inputs)after _ _ _ _ _ _(Gen.capture_causes oldledger)rest NextFlow Project RestLabels Raw.
 pose newledger:=Gen.advance(P.cycle choices before)(Debt.point_store choices before)oldledger.
 have CapFalse:Gen.capturingb(Debt.point_store choices before)=false by rewrite/Gen.capturingb Reset Flush NoCapture.
 have Index:Gen.capture_causes newledger=Gen.capture_causes oldledger by rewrite/newledger/Gen.advance Clear CapFalse.
 have Pending:Gen.pending_causes newledger=Gen.pending_causes oldledger by rewrite/newledger/Gen.advance Clear CapFalse.
 have Advance:E.advance choices before after(K.expected _ _ _ _ _ oldjoint)(K.last_retired _ _ _ _ _ oldjoint)=(E.retired_successor receipt,Some receipt) by rewrite/E.advance AfterCore Retire Receipt.
 have Replay:=E.next choices initial (Prefix.samples inputs) before after _ _ records(K.actual_effect_replay _ _ _ _ _ oldjoint)Run Link Eval.
 rewrite Advance /= in Replay.
 have Reference:=IMPCNetExpectedCursorStep.IMPCNetExpectedCursorStep.actual_from_observed_head choices inputs initial before after records
 (IMPCSchemaHeadView.IMPCSchemaHeadView.view_of _ _ _ _ _ oldjoint)Init Domain Run Link Eval Good Bank.
 change(E.reference_match choices after(E.advance choices before after(K.expected _ _ _ _ _ oldjoint)(K.last_retired _ _ _ _ _ oldjoint)).1)in Reference.
 rewrite Advance /= in Reference.
 have CellActual:forall c,List.In c cells ->forall cause,List.In cause(J.cell_causes c) ->K.cell_origin(IMPCReceiptCausalProvenance.IMPCReceiptCausalProvenance.instance choices initial (Prefix.samples inputs) after)c cause.
 { exact(IMPCExecutionChainTransport.IMPCExecutionChainTransport.all_payload
   (fun c=>forall cause,List.In cause(J.cell_causes c) ->K.cell_origin(IMPCReceiptCausalProvenance.IMPCReceiptCausalProvenance.instance choices initial (Prefix.samples inputs) after)c cause)
   rest cells
   (fun a b Same Actual=>IMPCExecutionChainTransport.IMPCExecutionChainTransport.causes_payload choices initial (Prefix.samples inputs) after after a b Same Actual)
   Align(fun c Member=>K.cell_causes_actual _ _ _ _ _ oldjoint c(InRest c Member))). }

 have PendingActual:forall cause,List.In cause(Gen.pending_causes oldledger) ->exists expected,IMPCActualCausalRoutes.IMPCActualCausalRoutes.pending choices initial (Prefix.samples inputs) after expected(J.next_cf_pc claim1)cause.
 { move=>cause Member. have[expected Fact]:=IMPCExecutionCoupledState.IMPCExecutionCoupledState.pending_realizes _ _ _ _ old cause Member.
   exists expected. rewrite Cursor. exact(IMPCActualCausalRoutes.IMPCActualCausalRoutes.pending_transport choices initial (Prefix.samples inputs) before after expected _ cause Fact Safe). }
 have CursorActual:forall cause,List.In cause(Gen.pending_causes oldledger) ->K.pending_origin(IMPCReceiptCausalProvenance.IMPCReceiptCausalProvenance.instance choices initial (Prefix.samples inputs) after)cause.
 { move=>cause Member. have[expected Fact]:=PendingActual cause Member.
   exists expected,(J.next_cf_pc claim1). exact(IMPCReceiptLedgerLift.IMPCReceiptLedgerLift.pending_lift choices initial (Prefix.samples inputs) after expected _ cause Fact). }
 have Suffix:=EC.suffix _ _ _ _ old.
 change(EC.physical_suffix choices initial(Prefix.samples inputs)before(K.cells _ _ _ _ _ oldjoint)(J.next_cf_pc(K.cursor _ _ _ _ _ oldjoint))(Gen.pending_causes oldledger))in Suffix.
 rewrite/EC.physical_suffix Shape in Suffix.
 have Ledger:=EC.successors _ _ _ _ old. rewrite Shape in Ledger.
 have Physical:K.cells_from(AR.instance choices initial(Prefix.samples inputs)before)(J.cell_pc retired)(retired::rest)(J.next_cf_pc(K.cursor _ _ _ _ _ oldjoint))(Gen.pending_causes oldledger).
 { split;last exact Suffix. left. rewrite/J.cell_pc low_low;first reflexivity. exact(leqnn 39). }
 have Removed:=IMPCPlainCursorRetirement.IMPCPlainCursorRetirement.actual_remove_here choices inputs initial before after records _ _ _ _ _ _ (J.cell_pc retired)retired rest _ _ owner receipt _ _ _ _ _ (K.cursor _ _ _ _ _ oldjoint)
 Init Domain Run(K.frontend_history _ _ _ _ _ oldjoint)Link Eval Retire Receipt Source OwnerPC NoRedirect Physical Ledger(K.physical_history _ _ _ _ _ oldjoint)(EC.cursor_plain _ _ _ _ old)(K.cursor_source _ _ _ _ _ oldjoint)(IMPCStrongNoCaptureStep.IMPCStrongNoCaptureStep.low_next_cf _).
 have Chain:K.cells_from(IMPCReceiptCausalProvenance.IMPCReceiptCausalProvenance.instance choices initial(Prefix.samples inputs)after)(E.retired_successor receipt)cells(J.next_cf_pc claim1)(Gen.pending_causes oldledger).
 { rewrite Cursor. apply(IMPCExecutionChainTransport.IMPCExecutionChainTransport.payload_chain choices initial(Prefix.samples inputs)after _ rest cells _ _ Align).
   exact(IMPCExecutionChainTransport.IMPCExecutionChainTransport.execution_quiet choices initial(Prefix.samples inputs)before after _ _ _ _ Quiet Removed). }
 have RestSuffix:EC.physical_suffix choices initial(Prefix.samples inputs)before rest(J.next_cf_pc(K.cursor _ _ _ _ _ oldjoint))(Gen.pending_causes oldledger).
 { destruct rest as[|child tail];first exact I. exact(proj2 Suffix). }
 pose nextjoint:={|K.expected:=E.retired_successor receipt;K.last_retired:=Some receipt;
 K.actual_effect_replay:=Replay;K.expected_reference:=Reference;K.cache:=c1;K.relay:=r1;K.physical_q:=q1;
 K.physical_seed:=K.physical_seed _ _ _ _ _ oldjoint;K.pending:=p1;K.physical_history:=AfterTrace;
 K.frontend_history:=NextFlow;K.cells:=cells;K.cursor:=claim1;K.live_complete:=Projection;K.live_sources:=Bindings;
 K.live_order:=Order;K.writeback_source:=WB;K.execute_source:=EX;K.cursor_source:=Realized;
 K.cell_causes_actual:=CellActual;K.cursor_causes:=Gen.pending_causes oldledger;K.cursor_causes_actual:=CursorActual;
 K.captured_pc_chain:=fun _=>Chain|}.
 unshelve refine(ex_intro _ {|IMPCExecutionCoupledState.IMPCExecutionCoupledState.ledger:=newledger;IMPCExecutionCoupledState.IMPCExecutionCoupledState.generated:=Gen.next choices initial (Prefix.samples inputs) before after oldledger records(IMPCExecutionCoupledState.IMPCExecutionCoupledState.generated _ _ _ _ old)Run Link Eval;IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint:=nextjoint;IMPCExecutionCoupledState.IMPCExecutionCoupledState.cursor_plain:=Plain|} _).

 - move=>c Member. rewrite Index. exact(Labels c Member).
 - exact(Logic.eq_sym Pending).
 - rewrite Pending. exact PendingActual.
 - change(IMPCExecutionCoupledState.IMPCExecutionCoupledState.physical_suffix choices initial (Prefix.samples inputs) after cells(J.next_cf_pc claim1)(Gen.pending_causes newledger)).
   rewrite Pending Cursor. apply(IMPCExecutionChainTransport.IMPCExecutionChainTransport.suffix_payload choices initial (Prefix.samples inputs) after _ cells _ _ Align).
   exact(IMPCExecutionChainTransport.IMPCExecutionChainTransport.suffix_quiet choices initial (Prefix.samples inputs) before after _ _ _ Quiet RestSuffix).
 - change(IMPCActualSuccessorLedger.IMPCActualSuccessorLedger.chain choices initial (Prefix.samples inputs) after cells(J.next_cf_pc claim1)(Gen.pending_causes newledger)).
   rewrite Pending Cursor. apply(IMPCActualPayloadTransport.IMPCActualPayloadTransport.successor_chain choices initial (Prefix.samples inputs) after _ cells _ _ Align).
   exact(IMPCActualSuccessorLedger.IMPCActualSuccessorLedger.quiet_chain choices initial (Prefix.samples inputs) before after _ _ _ Safe(SL.remove_head _ _ _ _ _ _ _ _ Ledger)).
 - constructor.
   + rewrite/NT.cells/IMPCActualNormalLiveStep.IMPCActualNormalLiveStep.logical/IMPCActualNormalLiveStep.IMPCActualNormalLiveStep.retired_count Retire NoCapture Shape /= cats0 drop0. exact Align.
   + reflexivity.
   + exact(Logic.eq_sym Advance).
   + move=>_. exact Cursor.
Qed.

Theorem actual_step choices inputs initial before after records(old:IMPCExecutionCoupledState.IMPCExecutionCoupledState.coupled choices initial (Prefix.samples inputs) before) owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial (Prefix.samples inputs) ->S.execution choices initial (Prefix.samples inputs) before records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial (Prefix.samples inputs) before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 is_zero(Store.acc 1297%num(Debt.point_store choices before))=true ->
 is_zero(Store.acc 1297%num(Debt.point_store choices after))=true ->
 is_zero(Store.acc 2%num(Debt.point_store choices before))=true ->
 is_zero(Store.acc 46584%num(Debt.point_store choices before))=true ->
 is_zero(Store.acc 1343%num(Debt.point_store choices before))=true ->
 is_zero(Store.acc 47254%num(Debt.point_store choices before))=true ->
 is_zero(Store.acc 47215%num(Debt.point_store choices before))=true ->
 E.retire_owner choices before=Some owner ->
 (forall c rest owner,K.cells _ _ _ _ _ (EC.joint _ _ _ _ old)=c::rest ->J.cell_owner c=Some owner ->J.wb_observed choices initial(Prefix.samples inputs)before owner ->J.cell_pc c=low 39(K.expected _ _ _ _ _ (EC.joint _ _ _ _ old))) ->
 (is_zero(Store.acc 1297%num(Debt.point_store choices before))=true ->RF.state_relation(V.view_state(P.actual choices before))) ->exists next:IMPCExecutionCoupledState.IMPCExecutionCoupledState.coupled choices initial (Prefix.samples inputs) after,NT.step choices initial (Prefix.samples inputs) before after old next.
Proof.
 move=>Init Domain Run Link Eval Core AfterCore Top NoRedirect Reset Flush NoCapture Retire Good Bank.
 have[retired[rest[receipt[Shape[Stage[Receipt[Source OwnerPC]]]]]]]:=IMPCExecutionRetirementHead.IMPCExecutionRetirementHead.actual_head choices inputs initial before records old owner Run Retire.
 exact(actual_from_head choices inputs initial before after records old owner receipt retired rest Init Domain Run Link Eval Core AfterCore Top NoRedirect Reset Flush NoCapture Retire Receipt Shape Source OwnerPC Good Bank).
Qed.
Print Assumptions actual_step.
End IMPCExecutionNetRetireQuietWitness.
