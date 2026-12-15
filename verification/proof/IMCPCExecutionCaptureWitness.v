From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTFrontendPipelineHistory EXMemoryReportExecutionAncestor FrontendDecoderOwnerLedger FrontendIMCLegalInstructionDomain IMCCaptureControlFacts IMCIdleWaitingCursor IMCPCActualCaptureChain IMCPCActualCaptureDispatcher IMCPCActualCaptureOutcome IMCPCActualCausalRoutes IMCPCActualLiveMaterialization IMCPCActualNormalLiveStep IMCPCActualPayloadTransport IMCPCActualSuccessorLedger IMCPCConcreteCausalLedger IMCPCExecutionCaptureChain IMCPCExecutionChainTransport IMCPCExecutionCoupledState IMCPCExecutionNormalTransition IMCPCExpectedCursorLedger IMCPCExpectedCursorQuietStep IMCPCGeneratedCausalLedger IMCPCJointInvariantDraft IMCPCJointSchema IMCPCLogicalRawSources IMCPCRealizedCursorCapture IMCPCReceiptCausalProvenance IMCPCReceiptLedgerLift LoadSynchronizedReceiptExecution MemoryQueueControlEdge.

Module IMCPCExecutionCaptureWitness.
Import IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.

Definition origin(c:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell):DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin:=Some(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store c).
Theorem actual_step choices reset_sample initial whole before after records(old:IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.coupled choices initial whole before):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 is_zero(Store.acc 1297%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 is_zero(Store.acc 1297%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices after))=true ->
 is_zero(Store.acc 2%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 is_zero(Store.acc 46584%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before) ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=None ->
 exists next:IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.coupled choices initial whole after,IMCPCExecutionNormalTransition.IMCPCExecutionNormalTransition.step choices initial whole before after old next.
Proof.
 move=>Init Domain Run Link Eval Core AfterCore Top NoRedirect Capture Retire.
 have[Reset[Flush Valid]]:=Capture.
 pose oldjoint:=IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ old. pose oldledger:=IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.ledger _ _ _ _ old.
 have Clear:=IMCIdleWaitingCursor.IMCIdleWaitingCursor.clear_cancel choices before Reset Flush.
 have PC:=IMCPCRealizedCursorCapture.IMCPCRealizedCursorCapture.actual_pc choices reset_sample initial whole before records(IMCPCJointSchema.IMCPCJointSchema.cache _ _ _ _ _ oldjoint)(IMCPCJointSchema.IMCPCJointSchema.relay _ _ _ _ _ oldjoint)(IMCPCJointSchema.IMCPCJointSchema.physical_q _ _ _ _ _ oldjoint)(IMCPCJointSchema.IMCPCJointSchema.physical_seed _ _ _ _ _ oldjoint)(IMCPCJointSchema.IMCPCJointSchema.pending _ _ _ _ _ oldjoint)(IMCPCJointSchema.IMCPCJointSchema.cursor _ _ _ _ _ oldjoint)Init Domain Run(IMCPCJointSchema.IMCPCJointSchema.physical_history _ _ _ _ _ oldjoint)(IMCPCJointSchema.IMCPCJointSchema.cursor_source _ _ _ _ _ oldjoint)Capture.
 have[c1[r1[q1[p1[claim1[Plain[AfterTrace[Realized[Plan[TailNew PendingNew]]]]]]]]]]:=IMCPCActualCaptureDispatcher.IMCPCActualCaptureDispatcher.actual_step choices reset_sample initial whole before after records oldledger(IMCPCJointSchema.IMCPCJointSchema.cache _ _ _ _ _ oldjoint)(IMCPCJointSchema.IMCPCJointSchema.relay _ _ _ _ _ oldjoint)(IMCPCJointSchema.IMCPCJointSchema.physical_q _ _ _ _ _ oldjoint)(IMCPCJointSchema.IMCPCJointSchema.physical_seed _ _ _ _ _ oldjoint)(IMCPCJointSchema.IMCPCJointSchema.pending _ _ _ _ _ oldjoint)(IMCPCJointSchema.IMCPCJointSchema.cursor _ _ _ _ _ oldjoint)Init Domain(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.generated _ _ _ _ old)Run(IMCPCJointSchema.IMCPCJointSchema.physical_history _ _ _ _ _ oldjoint)(IMCPCJointSchema.IMCPCJointSchema.cursor_source _ _ _ _ _ oldjoint)Link Capture.
 pose fresh:=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.CFCell(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Buffered(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes oldledger).
 pose logicalcells:=IMCPCJointSchema.IMCPCJointSchema.cells _ _ _ _ _ oldjoint++[::fresh].
 pose newledger:=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.advance(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)oldledger.
 have CapTrue:IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.capturingb(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=true by rewrite/IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.capturingb Reset Flush Valid.
 have Pending:IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes newledger=IMCPCActualCaptureOutcome.IMCPCActualCaptureOutcome.born choices before oldledger by rewrite/newledger/IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.advance Clear CapTrue.
 have NextFlow:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.step choices initial whole before after _ _ _ _ _ _(IMCPCJointSchema.IMCPCJointSchema.frontend_history _ _ _ _ _ oldjoint)Link Eval.
 have Project:=IMCPCActualNormalLiveStep.IMCPCActualNormalLiveStep.actual_projection choices initial whole before after records _ _ _ _ _ _(IMCPCJointSchema.IMCPCJointSchema.cells _ _ _ _ _ oldjoint)(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes oldledger)Run(IMCPCJointSchema.IMCPCJointSchema.frontend_history _ _ _ _ _ oldjoint)Link Eval Core Top NoRedirect(IMCPCJointSchema.IMCPCJointSchema.live_complete _ _ _ _ _ oldjoint).
 rewrite/IMCPCActualNormalLiveStep.IMCPCActualNormalLiveStep.logical/IMCPCActualNormalLiveStep.IMCPCActualNormalLiveStep.retired_count Retire Valid drop0 in Project.
 have Age:forall c,List.In c(IMCPCJointSchema.IMCPCJointSchema.cells _ _ _ _ _ oldjoint) ->Nat.lt(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before).
 { move=>c Member. have[_[_[Bound _]]]:=IMCPCJointSchema.IMCPCJointSchema.live_sources _ _ _ _ _ oldjoint c Member. exact Bound. }
 have LogicalLabels:=IMCPCActualNormalLiveStep.IMCPCActualNormalLiveStep.actual_labels choices before(IMCPCJointSchema.IMCPCJointSchema.cells _ _ _ _ _ oldjoint)oldledger Age(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.cell_labels _ _ _ _ old)Clear Reset Flush.
 rewrite/IMCPCActualNormalLiveStep.IMCPCActualNormalLiveStep.logical/IMCPCActualNormalLiveStep.IMCPCActualNormalLiveStep.retired_count Retire Valid drop0 in LogicalLabels.
 have PendingBefore:forall cause,List.In cause(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes oldledger) ->exists expected cursor,IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.pending choices initial whole before expected cursor cause.
 { move=>cause Member. have[expected Fact]:=IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.pending_realizes _ _ _ _ old cause Member. exists expected,(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc(IMCPCJointSchema.IMCPCJointSchema.cursor _ _ _ _ _ oldjoint)). exact Fact. }
 have Raw:=IMCPCLogicalRawSources.IMCPCLogicalRawSources.actual_logical_sources choices initial whole before _ (IMCPCJointSchema.IMCPCJointSchema.cells _ _ _ _ _ oldjoint)(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes oldledger)(IMCPCJointSchema.IMCPCJointSchema.live_sources _ _ _ _ _ oldjoint)PendingBefore.
 rewrite/IMCPCActualNormalLiveStep.IMCPCActualNormalLiveStep.logical/IMCPCActualNormalLiveStep.IMCPCActualNormalLiveStep.retired_count Retire Valid drop0 in Raw.
 have[cells[Projection[Bindings[Order[WB[EX[Labels Align]]]]]]]:=IMCPCActualLiveMaterialization.IMCPCActualLiveMaterialization.actual_cells choices initial whole after _ _ _ _ _ _(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.capture_causes newledger)logicalcells NextFlow Project LogicalLabels Raw.
 have Advance:IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance choices before after(IMCPCJointSchema.IMCPCJointSchema.expected _ _ _ _ _ oldjoint)(IMCPCJointSchema.IMCPCJointSchema.last_retired _ _ _ _ _ oldjoint)=(IMCPCJointSchema.IMCPCJointSchema.expected _ _ _ _ _ oldjoint,IMCPCJointSchema.IMCPCJointSchema.last_retired _ _ _ _ _ oldjoint) by rewrite/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance AfterCore Retire.
 have Replay:=IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.next choices initial whole before after _ _ records(IMCPCJointSchema.IMCPCJointSchema.actual_effect_replay _ _ _ _ _ oldjoint)Run Link Eval.
 rewrite Advance /= in Replay.
 have Reference:=IMCPCExpectedCursorQuietStep.IMCPCExpectedCursorQuietStep.actual_bubble choices initial whole before after records(IMCPCJointSchema.IMCPCJointSchema.expected _ _ _ _ _ oldjoint)(IMCPCJointSchema.IMCPCJointSchema.last_retired _ _ _ _ _ oldjoint)Run Link Eval(IMCPCJointSchema.IMCPCJointSchema.expected_reference _ _ _ _ _ oldjoint)AfterCore Retire.
 rewrite Advance /= in Reference.
 have LogicalActual:forall c,List.In c logicalcells ->forall cause,List.In cause(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes c) ->IMCPCJointSchema.IMCPCJointSchema.cell_origin(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole after)c cause.
 { move=>c Member cause InCause. apply List.in_app_or in Member as[Old|New].
   - exact(IMCPCJointSchema.IMCPCJointSchema.cell_causes_actual _ _ _ _ _ oldjoint c Old cause InCause).
   - destruct New as[Same|Empty];last contradiction. subst c.
     have[expected Fact]:=IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.pending_realizes _ _ _ _ old cause InCause.
     exists expected. apply IMCPCReceiptLedgerLift.IMCPCReceiptLedgerLift.cell_lift.
     exact(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.capture_transfer choices initial whole before records expected _ cause IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Buffered(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes oldledger)Fact Run Capture PC). }
 have CellActual:forall c,List.In c cells ->forall cause,List.In cause(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes c) ->IMCPCJointSchema.IMCPCJointSchema.cell_origin(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole after)c cause.
 { exact(IMCPCExecutionChainTransport.IMCPCExecutionChainTransport.all_payload(fun c=>forall cause,List.In cause(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes c) ->IMCPCJointSchema.IMCPCJointSchema.cell_origin(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole after)c cause)logicalcells cells(fun a b Same Actual=>IMCPCExecutionChainTransport.IMCPCExecutionChainTransport.causes_payload choices initial whole after after a b Same Actual)Align LogicalActual). }
 have CursorActual:forall cause,List.In cause(IMCPCActualCaptureOutcome.IMCPCActualCaptureOutcome.born choices before oldledger) ->IMCPCJointSchema.IMCPCJointSchema.pending_origin(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole after)cause.
 { move=>cause Member. have[expected Fact]:=PendingNew cause Member. exists expected,(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim1).
   exact(IMCPCReceiptLedgerLift.IMCPCReceiptLedgerLift.pending_lift choices initial whole after expected _ cause Fact). }
 have LogicalChain:IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole after)(IMCPCJointSchema.IMCPCJointSchema.expected _ _ _ _ _ oldjoint)logicalcells(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim1)(IMCPCActualCaptureOutcome.IMCPCActualCaptureOutcome.born choices before oldledger).
 { apply(IMCPCExecutionCaptureChain.IMCPCExecutionCaptureChain.capture_append choices initial whole before after records _ _ _ _ _ _ Run Capture PC).
   - have OldChain:=IMCPCJointSchema.IMCPCJointSchema.captured_pc_chain _ _ _ _ _ oldjoint Core. rewrite(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.pending_labels _ _ _ _ old)in OldChain. exact OldChain.
   - exact(IMCPCReceiptLedgerLift.IMCPCReceiptLedgerLift.chain_lift choices initial whole after _ _ _ _ TailNew). }
 have Chain:=IMCPCExecutionChainTransport.IMCPCExecutionChainTransport.payload_chain choices initial whole after _ logicalcells cells _ _ Align LogicalChain.
 have LogicalSuccessors:=IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.capture_append choices initial whole before after records(IMCPCJointSchema.IMCPCJointSchema.cells _ _ _ _ _ oldjoint)_ _ _ _ Run Capture PC(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.successors _ _ _ _ old)Plan.
 have Successors:=IMCPCActualPayloadTransport.IMCPCActualPayloadTransport.successor_chain choices initial whole after logicalcells cells _ _ Align LogicalSuccessors.
 have LogicalSuffix:IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.physical_suffix choices initial whole after logicalcells(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim1)(IMCPCActualCaptureOutcome.IMCPCActualCaptureOutcome.born choices before oldledger).
 { case Cells:(IMCPCJointSchema.IMCPCJointSchema.cells _ _ _ _ _ oldjoint)=>[|c rest].
   - rewrite/logicalcells Cells/IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.physical_suffix /=. exact TailNew.
   - rewrite/logicalcells Cells/IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.physical_suffix /=.
     have OldSuffix:=IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.suffix _ _ _ _ old.
     change(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.physical_suffix choices initial whole before(IMCPCJointSchema.IMCPCJointSchema.cells _ _ _ _ _ oldjoint)(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc(IMCPCJointSchema.IMCPCJointSchema.cursor _ _ _ _ _ oldjoint))(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes oldledger))in OldSuffix.
     rewrite Cells/IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.physical_suffix in OldSuffix.
     exact(IMCPCActualCaptureChain.IMCPCActualCaptureChain.capture_append choices initial whole before after records(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_prediction c)rest _ _ _ _ Run Capture PC OldSuffix TailNew). }
 have Suffix:=IMCPCExecutionChainTransport.IMCPCExecutionChainTransport.suffix_payload choices initial whole after logicalcells cells _ _ Align LogicalSuffix.
 pose nextjoint:={|IMCPCJointSchema.IMCPCJointSchema.expected:=IMCPCJointSchema.IMCPCJointSchema.expected _ _ _ _ _ oldjoint;IMCPCJointSchema.IMCPCJointSchema.last_retired:=IMCPCJointSchema.IMCPCJointSchema.last_retired _ _ _ _ _ oldjoint;
 IMCPCJointSchema.IMCPCJointSchema.actual_effect_replay:=Replay;IMCPCJointSchema.IMCPCJointSchema.expected_reference:=Reference;IMCPCJointSchema.IMCPCJointSchema.cache:=c1;IMCPCJointSchema.IMCPCJointSchema.relay:=r1;IMCPCJointSchema.IMCPCJointSchema.physical_q:=q1;
 IMCPCJointSchema.IMCPCJointSchema.physical_seed:=IMCPCJointSchema.IMCPCJointSchema.physical_seed _ _ _ _ _ oldjoint;IMCPCJointSchema.IMCPCJointSchema.pending:=p1;IMCPCJointSchema.IMCPCJointSchema.physical_history:=AfterTrace;
 IMCPCJointSchema.IMCPCJointSchema.frontend_history:=NextFlow;IMCPCJointSchema.IMCPCJointSchema.cells:=cells;IMCPCJointSchema.IMCPCJointSchema.cursor:=claim1;IMCPCJointSchema.IMCPCJointSchema.live_complete:=Projection;IMCPCJointSchema.IMCPCJointSchema.live_sources:=Bindings;
 IMCPCJointSchema.IMCPCJointSchema.live_order:=Order;IMCPCJointSchema.IMCPCJointSchema.writeback_source:=WB;IMCPCJointSchema.IMCPCJointSchema.execute_source:=EX;IMCPCJointSchema.IMCPCJointSchema.cursor_source:=Realized;
 IMCPCJointSchema.IMCPCJointSchema.cell_causes_actual:=CellActual;IMCPCJointSchema.IMCPCJointSchema.cursor_causes:=IMCPCActualCaptureOutcome.IMCPCActualCaptureOutcome.born choices before oldledger;IMCPCJointSchema.IMCPCJointSchema.cursor_causes_actual:=CursorActual;
 IMCPCJointSchema.IMCPCJointSchema.captured_pc_chain:=fun _=>Chain|}.
 unshelve refine(ex_intro _ {|IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.ledger:=newledger;IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.generated:=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.next choices initial whole before after oldledger records(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.generated _ _ _ _ old)Run Link Eval;IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint:=nextjoint;IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.cursor_plain:=Plain|} _).

 - exact Labels.
 - exact(Logic.eq_sym Pending).
 - rewrite Pending. exact PendingNew.
 - change(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.physical_suffix choices initial whole after cells(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim1)(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes newledger)). rewrite Pending. exact Suffix.
 - change(IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.chain choices initial whole after cells(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim1)(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes newledger)). rewrite Pending. exact Successors.
 - constructor.
   + rewrite/IMCPCExecutionNormalTransition.IMCPCExecutionNormalTransition.cells/IMCPCActualNormalLiveStep.IMCPCActualNormalLiveStep.logical/IMCPCActualNormalLiveStep.IMCPCActualNormalLiveStep.retired_count Retire Valid drop0. exact Align.
   + reflexivity.
   + exact(Logic.eq_sym Advance).
   + move=>NoCapture. by rewrite Valid in NoCapture.
Qed.
End IMCPCExecutionCaptureWitness.
