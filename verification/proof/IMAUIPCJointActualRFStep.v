From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require AUIPCJointFrontierRFStep IMNoExceptionSelectedPCWB JumpPCRFJointFrontier ReferenceJumpNoExceptionPC IMNoExceptionActualPoint ActualReferenceReset IMStrictLinkedCheckerWindow LoadLDConditionalLocalStep IMNoExceptionLoadObservationControl IMSelectedLoadStrictDataHead IMStrictLinkedCheckerWindow LoadNarrowReferenceReadKnownWB ReferenceNarrowLoadOperandSum ReferenceNarrowLoadDataShape DUTLoadNarrowFormatSelect.
Module IMAUIPCJointActualRFStep.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module W:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.
Module WB:=IMNoExceptionSelectedPCWB.IMNoExceptionSelectedPCWB.
Module I:=IMPCArithmeticCapture.IMPCArithmeticCapture.
Module J:=JumpPCRFJointFrontier.JumpPCRFJointFrontier.
Module Success:=ReferenceJumpNoExceptionPC.ReferenceJumpNoExceptionPC.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module RF:=RFPhaseCorrespondence.RFPhaseCorrespondence.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
(* Same actual S.link, with RF plus owner-PC correspondence as the internal
   mutual induction hypothesis. No result/PC equality is an environment cut. *)
Theorem actual_joint_rf_step choices inputs initial before after records events owner:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 ledger_history choices(P.cycle choices before)(P.states choices before)(P.tokens choices before)(P.stores choices before)events ->
 J.joint(P.actual choices before)(P.tokens choices before) ->
 T.checker_token(P.tokens choices after)=Some owner ->
 is_zero(Store.acc(I.guard I.OpAUIPC)(A.lane_store(P.actual choices after)))=false ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))=true ->RF.state_relation(V.view_state(P.actual choices after)).
Proof.
 move=>Initialize Domain Past Link Evaluate Ledger Joint Slot Selected Reset.
 have[ex[ex_records[EXExecution[First EXSlot]]]]:=W.previous_ex choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records owner Past Link Slot.
 have[middle[reference[MiddleStore ReferenceStore]]]:=W.two_views choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)ex before after First Link.
 have SelectedThree:is_zero(Store.acc(I.guard I.OpAUIPC)(A.lane_store reference))=false by rewrite ReferenceStore.
 have Unit:=@WB.selected_wb_fu choices inputs initial ex ex_records EXExecution Initialize Domain(P.inputs choices before)(P.states choices before)(P.inputs choices after)(P.states choices after)middle reference owner I.OpAUIPC EXSlot SelectedThree.
 rewrite MiddleStore in Unit.
 have[checker[CheckerStore CheckerState]]:=W.next_view choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after Link.
 have Cycle:=PF.link_cycle Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after Link.
 have Eval:=Evaluate. rewrite Cycle in Eval.
 have Active:is_zero(Store.acc(I.guard I.OpAUIPC)(A.lane_store checker))=false by rewrite CheckerStore.
 pose next_records:=LoadDataReceiptHistory.LoadDataReceiptHistory.advance(MemoryQueueHistory.MemoryQueueHistory.event_of Q.LoadQueue(V.view_state(P.actual choices after)))(P.entry choices after)(LoadDataQueueContents.LoadDataQueueContents.payload(V.view_state(P.actual choices after)))records.
 have Current:S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after next_records:=S.next choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records Past Link Evaluate.
 have CheckReset:is_zero(Store.acc 1297%num(A.lane_store checker))=true by rewrite CheckerStore.
 have TokenSlot:T.checker_token(T.advance_tokens(P.cycle choices before)(A.lane_store(P.actual choices before))(P.tokens choices before))=Some owner.
 { destruct Link. exact Slot. }
 have Result:=AUIPCJointFrontierRFStep.AUIPCJointFrontierRFStep.normal_rf_step choices(P.cycle choices before)(P.previous choices before)(P.inputs choices before)(P.states choices before)(P.inputs choices after)(P.states choices after)(P.tokens choices before)(P.stores choices before)events owner(P.actual choices before)checker Ledger Eval TokenSlot Active CheckReset Unit Joint.
 by rewrite CheckerState in Result.
Qed.
Print Assumptions actual_joint_rf_step.
End IMAUIPCJointActualRFStep.
