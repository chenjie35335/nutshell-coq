From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMStrictLinkedCheckerWindow IMKnownDispatchPolicy IMNoExceptionActualPoint IMNoExceptionSelectedArithmeticWB ReferenceIMActualSelection ActualReferenceReset EXTokenHistoryValidity EXFunctionHistoryRaw RFPhaseIdlePreservation.
Module IMActualKnownLinkStep.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module W:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.
Module K:=IMKnownDispatchPolicy.IMKnownDispatchPolicy.
Module X:=IMActualInstructionDispatch.IMActualInstructionDispatch.
Module O:=IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module H:=LoadDataReceiptHistory.LoadDataReceiptHistory.
Module MQ:=MemoryQueueHistory.MemoryQueueHistory.
Module Data:=LoadDataQueueContents.LoadDataQueueContents.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module RF:=RFPhaseCorrespondence.RFPhaseCorrespondence.
Module Legacy:=RFPhaseMixedMAllCAddiwTrace.RFPhaseMixedMAllCAddiwTrace.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Definition pending_at {choices}(after:P.point choices):Prop:=exists row code,List.In(row,code)X.catalogue /\is_zero(Store.acc(X.guard code)(A.lane_store(P.actual choices after)))=false /\K.pending code=true.
Theorem actual_step choices inputs initial before after records events owner:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 ledger_history choices(P.cycle choices before)(P.states choices before)(P.tokens choices before)(P.stores choices before)events ->
 (is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->RF.state_relation(V.view_state(P.actual choices before))) ->
 T.checker_token(P.tokens choices after)=Some owner ->is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))=true ->
 K.div_boundary(A.lane_store(P.actual choices after)) ->RF.state_relation(V.view_state(P.actual choices after)) \/pending_at after.
Proof.
 move=>Initialize Domain Past Link Evaluate Ledger Previous Slot Reset DivBoundary.
 pose next_records:=H.advance(MQ.event_of Q.LoadQueue(V.view_state(P.actual choices after)))(P.entry choices after)(Data.payload(V.view_state(P.actual choices after)))records.
 have Current:S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after next_records:=S.next choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records Past Link Evaluate.
 have Origin:=@O.actual_origin choices inputs initial after next_records Current.
 have Tokens:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices(P.cycle choices after)(P.states choices after)(P.tokens choices after)(P.stores choices after)Origin.
 have[_[_ ValidSlot]]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices(P.cycle choices after)(P.states choices after)(P.tokens choices after)Tokens(V.view_state(P.actual choices after))(V.view_root(P.actual choices after)).
 rewrite Slot /T.occupied /T.active in ValidSlot.
 have Valid:is_zero(Store.acc 9772%num(A.lane_store(P.actual choices after)))=false.
 { case Idle:(is_zero(Store.acc 9772%num(A.lane_store(P.actual choices after))))in ValidSlot|-*;first discriminate ValidSlot. reflexivity. }
 have[row[Member Selected]]:=ReferenceIMActualSelection.ReferenceIMActualSelection.same_run_selected choices _ initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after next_records Initialize Domain Current Valid.
 have[code[Entry Active]]:=X.actual_dispatch(P.actual choices after)row Member Selected.
 have[ex[ex_records[EXExecution[First EXSlot]]]]:=W.previous_ex choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records owner Past Link Slot.
 have[middle[reference[MiddleStore ReferenceStore]]]:=W.two_views choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)ex before after First Link.
 have SelectedView:is_zero(Store.acc(X.guard code)(A.lane_store reference))=false by rewrite ReferenceStore.
 have NoException:D.reference_clear(A.lane_store reference).
 { rewrite ReferenceStore. exact(IMNoExceptionActualPoint.IMNoExceptionActualPoint.reference_clear choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after next_records Domain Current). }
 have RefReset:is_zero(Store.acc 8902%num(A.lane_store reference))=true.
 { by rewrite ReferenceStore(ActualReferenceReset.ActualReferenceReset.reference_reset_equal(P.actual choices after)). }
 have DivView:K.div_boundary(A.lane_store reference)by rewrite ReferenceStore.
 have Result:=@K.dispatch_allowed choices inputs initial ex ex_records EXExecution Initialize Domain
 (P.inputs choices before)(P.states choices before)(P.inputs choices after)(P.states choices after)middle reference owner row code EXSlot Entry SelectedView NoException RefReset DivView.
 destruct Result as[Allowed|Pending].
 - have Cycle:=PF.link_cycle Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)ex before First.
   rewrite MiddleStore ReferenceStore -Cycle in Allowed.
   destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
   cbn[P.point_of P.cycle P.states P.tokens P.stores P.inputs P.actual]in Ledger,Previous,Evaluate,Slot,Reset,Allowed|-*.
   left. exact(Legacy.active_handler choices k older i0 s0 i1 s1 tokens stores events v0 v1 owner Ledger Evaluate Slot Reset Allowed Previous).
 - right. exists row,code. exact(conj Entry(conj Active Pending)).
Qed.
Print Assumptions actual_step.
End IMActualKnownLinkStep.
