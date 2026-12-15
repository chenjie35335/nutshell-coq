From NutProof Require IMCExceptionRFActualReadOldHead IMCExceptionRFTurn.

From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MemoryOriginalPrefixLinkedLabels EXMemoryReportExecutionAncestorResetFacts.
Module IMCExceptionRFActualReadStrictDataHead.
Lemma erased_singleton records captured:LoadDataReceiptHistory.LoadDataReceiptHistory.erase records=[::Some captured] ->exists value,records=[::(Some captured,value)].
Proof.
 destruct records as[|[tag value]tail];move=>Equal;first discriminate Equal.
 cbn[LoadDataReceiptHistory.LoadDataReceiptHistory.erase map fst]in Equal. injection Equal as Label Rest. subst tag.
 destruct tail as[|item tail];last discriminate Rest.
 exists value. reflexivity.
Qed.
(* Head shape and its WB owner are CONCLUSIONS of the actual sameS path.
   Prefix ghost identity transports the automatic memory singleton to the
   exact supplied predecessor; no head/token/data equation is a premise. *)
Theorem actual_head choices inputs initial before after records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->IMCExceptionRFTurn.IMCExceptionRFTurn.turn choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 is_zero(Store.acc 8781%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false ->is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->
 exists owner issue captured value,records=[::(Some captured,value)] /\EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner /\EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)=Some owner /\EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices after owner=Some issue.
Proof.
 move=>Initialize Along Domain Past Link Evaluate ReadValid Reset.
 pose next_records:=LoadDataReceiptHistory.LoadDataReceiptHistory.advance(MemoryQueueHistory.MemoryQueueHistory.event_of MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices after)(LoadDataQueueContents.LoadDataQueueContents.payload(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))records.
 have Current:LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after next_records:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records Past Link Evaluate.
 have[owner[issue[captured[prior[OldLink[Singleton[Token[Checker At]]]]]]]]:=IMCExceptionRFActualReadOldHead.IMCExceptionRFActualReadOldHead.actual_old_head choices inputs initial after next_records Initialize Along (proj2 Domain) Current ReadValid Reset.
 have Labels:=MemoryOriginalPrefixLinkedLabels.MemoryOriginalPrefixLinkedLabels.shared_actual_target_labels MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before prior after Link OldLink.
 have Erased:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.erased_labels choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records Past.
 rewrite Labels Singleton in Erased.
 have[value Records]:=erased_singleton records captured Erased.
 have WB:=EXMemoryReportExecutionAncestorResetFacts.EXMemoryReportExecutionAncestorResetFacts.checker_next_has_previous_wb MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after owner Link Checker.
 exists owner,issue,captured,value. exact(conj Records(conj Token(conj WB At))).
Qed.
End IMCExceptionRFActualReadStrictDataHead.
