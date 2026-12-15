From NutProof Require IMCExceptionExecutionFrame IMCExceptionNormalTransition.
From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTFrontendPipelineHistory EXMemoryReportExecutionAncestor FrontendDecoderOwnerLedger FrontendIMCLegalInstructionDomain IBFWaitingFirstConsumer IMCIdleWaitingCursor IMCPCActualCausalRoutes IMCPCActualLiveMaterialization IMCPCActualNormalLiveStep IMCPCActualPayloadTransport IMCPCActualSuccessorLedger IMCPCConcreteCausalLedger IMCPCExecutionChainTransport IMCPCExecutionCoupledState IMCPCExecutionNormalTransition IMCPCExpectedCursorLedger IMCPCExpectedCursorQuietStep IMCPCGeneratedCausalLedger IMCPCJointInvariantDraft IMCPCJointSchema IMCPCPlainCursorNoCapture IMCPCReceiptCausalProvenance IMCPCReceiptLedgerLift LoadSynchronizedReceiptExecution MemoryQueueControlEdge.

Module IMCExceptionQuietWitness.
Import IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.

Definition origin(c:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell):DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin:=Some(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store c).
Theorem actual_step choices reset_sample initial whole before after records(old:IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.coupled choices initial whole before):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 is_zero(Store.acc 1297%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 is_zero(Store.acc 1297%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices after))=true ->
 is_zero(Store.acc 2%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 is_zero(Store.acc 46584%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 is_zero(Store.acc 1343%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 is_zero(Store.acc 47254%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 is_zero(Store.acc 47215%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=None ->exists next:IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.coupled choices initial whole after,IMCExceptionNormalTransition.IMCExceptionNormalTransition.step choices initial whole before after old next.
Proof.
 move=>Init Domain Run Link Eval Core AfterCore Top NoRedirect Reset Flush NoCapture Retire.
 pose oldjoint:=IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ old. pose oldledger:=IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.ledger _ _ _ _ old.
 have Clear:=IMCIdleWaitingCursor.IMCIdleWaitingCursor.clear_cancel choices before Reset Flush.
 have Quiet:=IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.advance choices initial whole before before after records(IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.same choices initial whole before)Run Link Eval Reset Flush NoCapture.
 have Safe:=IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.waiting_safe choices initial whole before after Quiet.
 have[c1[r1[q1[p1[claim1[AfterTrace[Realized[Cursor Plain]]]]]]]]:=IMCPCPlainCursorNoCapture.IMCPCPlainCursorNoCapture.actual_step choices reset_sample initial whole before after records(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cache _ _ _ _ _ oldjoint)(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.relay _ _ _ _ _ oldjoint)(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.physical_q _ _ _ _ _ oldjoint)(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.physical_seed _ _ _ _ _ oldjoint)(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.pending _ _ _ _ _ oldjoint)(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor _ _ _ _ _ oldjoint)Init Domain Run(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.physical_history _ _ _ _ _ oldjoint)Link(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.cursor_plain _ _ _ _ old)(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor_source _ _ _ _ _ oldjoint)Clear NoCapture.
 have NextFlow:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.step choices initial whole before after _ _ _ _ _ _(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.frontend_history _ _ _ _ _ oldjoint)Link Eval.
 have Project:=IMCPCActualNormalLiveStep.IMCPCActualNormalLiveStep.actual_projection choices initial whole before after records _ _ _ _ _ _(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells _ _ _ _ _ oldjoint)(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes oldledger)Run(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.frontend_history _ _ _ _ _ oldjoint)Link Eval Core Top NoRedirect(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.live_complete _ _ _ _ _ oldjoint).
 rewrite/IMCPCActualNormalLiveStep.IMCPCActualNormalLiveStep.logical/IMCPCActualNormalLiveStep.IMCPCActualNormalLiveStep.retired_count Retire NoCapture drop0 cats0 in Project.
 have Raw:forall c,List.In c(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells _ _ _ _ _ oldjoint) ->forall cause,List.In cause(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes c) ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_sources choices initial whole cause.
 { move=>c Member. have[_[_[_[_ Raw]]]]:=IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.live_sources _ _ _ _ _ oldjoint c Member. exact Raw. }
 have[cells[Projection[Bindings[Order[WB[EX[Labels Align]]]]]]]:=IMCPCActualLiveMaterialization.IMCPCActualLiveMaterialization.actual_cells choices initial whole after _ _ _ _ _ _(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.capture_causes oldledger)(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells _ _ _ _ _ oldjoint)NextFlow Project(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.cell_labels _ _ _ _ old)Raw.
 pose newledger:=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.advance(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)oldledger.
 have CapFalse:IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.capturingb(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=false by rewrite/IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.capturingb Reset Flush NoCapture.
 have Index:IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.capture_causes newledger=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.capture_causes oldledger by rewrite/newledger/IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.advance Clear CapFalse.
 have Pending:IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes newledger=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes oldledger by rewrite/newledger/IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.advance Clear CapFalse.
 have Advance:IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance choices before after(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected _ _ _ _ _ oldjoint)(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.last_retired _ _ _ _ _ oldjoint)=(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected _ _ _ _ _ oldjoint,IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.last_retired _ _ _ _ _ oldjoint) by rewrite/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance AfterCore Retire.
 have Replay:=IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.bubble choices initial whole before after _ _ records(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.actual_effect_replay _ _ _ _ _ oldjoint)Run Link Eval Retire.
 rewrite Advance /= in Replay.
 have Reference:=IMCPCExpectedCursorQuietStep.IMCPCExpectedCursorQuietStep.actual_bubble choices initial whole before after records(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected _ _ _ _ _ oldjoint)(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.last_retired _ _ _ _ _ oldjoint)Run Link Eval(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected_reference _ _ _ _ _ oldjoint)AfterCore Retire.
 rewrite Advance /= in Reference.
 have CellActual:forall c,List.In c cells ->forall cause,List.In cause(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes c) ->IMCPCJointSchema.IMCPCJointSchema.cell_origin(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole after)c cause.
 { exact(IMCPCExecutionChainTransport.IMCPCExecutionChainTransport.all_payload
   (fun c=>forall cause,List.In cause(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes c) ->IMCPCJointSchema.IMCPCJointSchema.cell_origin(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole after)c cause)
   (IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells _ _ _ _ _ oldjoint)cells
   (fun a b Same Actual=>IMCPCExecutionChainTransport.IMCPCExecutionChainTransport.causes_payload choices initial whole after after a b Same Actual)
   Align(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cell_causes_actual _ _ _ _ _ oldjoint)). }

 have PendingActual:forall cause,List.In cause(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes oldledger) ->exists expected,IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.pending choices initial whole after expected(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim1)cause.
 { move=>cause Member. have[expected Fact]:=IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.pending_realizes _ _ _ _ old cause Member.
   exists expected. rewrite Cursor. exact(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.pending_transport choices initial whole before after expected _ cause Fact Safe). }
 have CursorActual:forall cause,List.In cause(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes oldledger) ->IMCPCJointSchema.IMCPCJointSchema.pending_origin(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole after)cause.
 { move=>cause Member. have[expected Fact]:=PendingActual cause Member.
   exists expected,(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim1). exact(IMCPCReceiptLedgerLift.IMCPCReceiptLedgerLift.pending_lift choices initial whole after expected _ cause Fact). }
 have Chain:IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole after)(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected _ _ _ _ _ oldjoint)cells(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim1)(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes oldledger).
 { rewrite Cursor. apply(IMCPCExecutionChainTransport.IMCPCExecutionChainTransport.payload_chain choices initial whole after _ _ cells _ _ Align).
   apply(IMCPCExecutionChainTransport.IMCPCExecutionChainTransport.execution_quiet choices initial whole before after _ _ _ _ Quiet).
   have OldChain:=IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.captured_pc_chain _ _ _ _ _ oldjoint Core.
   rewrite(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.pending_labels _ _ _ _ old)in OldChain. exact OldChain. }
 pose nextjoint:={|IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected:=IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected _ _ _ _ _ oldjoint;IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.last_retired:=IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.last_retired _ _ _ _ _ oldjoint;
 IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.actual_effect_replay:=Replay;IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected_reference:=Reference;IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cache:=c1;IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.relay:=r1;IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.physical_q:=q1;
 IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.physical_seed:=IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.physical_seed _ _ _ _ _ oldjoint;IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.pending:=p1;IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.physical_history:=AfterTrace;
 IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.frontend_history:=NextFlow;IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells:=cells;IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor:=claim1;IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.live_complete:=Projection;IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.live_sources:=Bindings;
 IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.live_order:=Order;IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.writeback_source:=WB;IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.execute_source:=EX;IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor_source:=Realized;
 IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cell_causes_actual:=CellActual;IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor_causes:=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes oldledger;IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor_causes_actual:=CursorActual;
 IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.captured_pc_chain:=fun _=>Chain|}.
 unshelve refine(ex_intro _ {|IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.ledger:=newledger;IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.generated:=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.next choices initial whole before after oldledger records(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.generated _ _ _ _ old)Run Link Eval;IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint:=nextjoint;IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.cursor_plain:=Plain|} _).

 - move=>c Member. rewrite Index. exact(Labels c Member).
 - exact(Logic.eq_sym Pending).
 - rewrite Pending. exact PendingActual.
 - change(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.physical_suffix choices initial whole after cells(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim1)(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes newledger)).
   rewrite Pending Cursor. apply(IMCPCExecutionChainTransport.IMCPCExecutionChainTransport.suffix_payload choices initial whole after _ cells _ _ Align).
   exact(IMCPCExecutionChainTransport.IMCPCExecutionChainTransport.suffix_quiet choices initial whole before after _ _ _ Quiet(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.suffix _ _ _ _ old)).
 - change(IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.chain choices initial whole after cells(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim1)(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes newledger)).
   rewrite Pending Cursor. apply(IMCPCActualPayloadTransport.IMCPCActualPayloadTransport.successor_chain choices initial whole after _ cells _ _ Align).
   exact(IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.quiet_chain choices initial whole before after _ _ _ Safe(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.successors _ _ _ _ old)).
 - constructor.
   + rewrite/IMCExceptionNormalTransition.IMCExceptionNormalTransition.cells/IMCPCActualNormalLiveStep.IMCPCActualNormalLiveStep.logical/IMCPCActualNormalLiveStep.IMCPCActualNormalLiveStep.retired_count Retire NoCapture drop0 cats0. exact Align.
   + reflexivity.
   + exact(Logic.eq_sym Advance).
   + move=>_. exact Cursor.
Qed.
End IMCExceptionQuietWitness.
