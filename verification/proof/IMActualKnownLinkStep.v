From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMStrictLinkedCheckerWindow IMKnownDispatchPolicy IMNoExceptionActualPoint IMNoExceptionSelectedArithmeticWB ReferenceIMActualSelection ActualReferenceReset EXTokenHistoryValidity EXFunctionHistoryRaw RFPhaseIdlePreservation.
Module IMActualKnownLinkStep.




















Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Definition pending_at {choices}(after:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Prop:=exists row code,List.In(row,code)NutProof.IMActualInstructionDispatch.IMActualInstructionDispatch.catalogue /\is_zero(Store.acc(NutProof.IMActualInstructionDispatch.IMActualInstructionDispatch.guard code)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false /\NutProof.IMKnownDispatchPolicy.IMKnownDispatchPolicy.pending code=true.
Theorem actual_step choices inputs initial before after records events owner:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 NutProof.IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 ledger_history choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before)events ->
 (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->NutProof.RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)=Some owner ->is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->
 NutProof.IMKnownDispatchPolicy.IMKnownDispatchPolicy.div_boundary(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)) ->NutProof.RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)) \/pending_at after.
Proof.
 move=>Initialize Domain Past Link Evaluate Ledger Previous Slot Reset DivBoundary.
 pose next_records:=NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.advance(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices after)(NutProof.LoadDataQueueContents.LoadDataQueueContents.payload(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))records.
 have Current:NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after next_records:=NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records Past Link Evaluate.
 have Origin:=@NutProof.IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.actual_origin choices inputs initial after next_records Current.
 have Tokens:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices after)Origin.
 have[_[_ ValidSlot]]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)Tokens(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)).
 rewrite Slot /NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied /NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.active in ValidSlot.
 have Valid:is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false.
 { case Idle:(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))))in ValidSlot|-*;first discriminate ValidSlot. reflexivity. }
 have[row[Member Selected]]:=ReferenceIMActualSelection.ReferenceIMActualSelection.same_run_selected choices _ initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after next_records Initialize Domain Current Valid.
 have[code[Entry Active]]:=NutProof.IMActualInstructionDispatch.IMActualInstructionDispatch.actual_dispatch(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)row Member Selected.
 have[ex[ex_records[EXExecution[First EXSlot]]]]:=NutProof.IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.previous_ex choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records owner Past Link Slot.
 have[middle[reference[MiddleStore ReferenceStore]]]:=NutProof.IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.two_views choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)ex before after First Link.
 have SelectedView:is_zero(Store.acc(NutProof.IMActualInstructionDispatch.IMActualInstructionDispatch.guard code)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference))=false by rewrite ReferenceStore.
 have NoException:NutProof.IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.reference_clear(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference).
 { rewrite ReferenceStore. exact(IMNoExceptionActualPoint.IMNoExceptionActualPoint.reference_clear choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after next_records Domain Current). }
 have RefReset:is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference))=true.
 { by rewrite ReferenceStore(ActualReferenceReset.ActualReferenceReset.reference_reset_equal(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)). }
 have DivView:NutProof.IMKnownDispatchPolicy.IMKnownDispatchPolicy.div_boundary(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference)by rewrite ReferenceStore.
 have Result:=@NutProof.IMKnownDispatchPolicy.IMKnownDispatchPolicy.dispatch_allowed choices inputs initial ex ex_records EXExecution Initialize Domain
 (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)middle reference owner row code EXSlot Entry SelectedView NoException RefReset DivView.
 destruct Result as[Allowed|Pending].
 - have Cycle:=NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)ex before First.
   rewrite MiddleStore ReferenceStore -Cycle in Allowed.
   destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
   cbn[NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual]in Ledger,Previous,Evaluate,Slot,Reset,Allowed|-*.
   left. exact(NutProof.RFPhaseMixedMAllCAddiwTrace.RFPhaseMixedMAllCAddiwTrace.active_handler choices k older i0 s0 i1 s1 tokens stores events v0 v1 owner Ledger Evaluate Slot Reset Allowed Previous).
 - right. exists row,code. exact(conj Entry(conj Active Pending)).
Qed.
End IMActualKnownLinkStep.
