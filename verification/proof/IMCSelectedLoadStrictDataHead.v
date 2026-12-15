From NutProof Require IMCNoExceptionExecutionDomain.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCNoExceptionActualPoint ActualReferenceReset ReferenceIMLoadNoExceptionReadValid IMCActualReadStrictDataHead MemoryOriginalPrefixLinkedLabels EXMemoryReportExecutionAncestorResetFacts.
Module IMCSelectedLoadStrictDataHead.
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
Theorem actual_head choices inputs initial before after records n:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->n<7 ->
 is_zero(Store.acc(ReferenceIMLoadSelection.ReferenceIMLoadSelection.guard n)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false ->is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->
 exists owner issue captured value,records=[::(Some captured,value)] /\EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner /\EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)=Some owner /\EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices after owner=Some issue.
Proof.
 move=>Initialize Along Domain Past Link Evaluate Bound Selected Reset.
 pose next_records:=LoadDataReceiptHistory.LoadDataReceiptHistory.advance(MemoryQueueHistory.MemoryQueueHistory.event_of MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices after)(LoadDataQueueContents.LoadDataQueueContents.payload(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))records.
 have Current:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records Past Link Evaluate.
 have Clear:=IMCNoExceptionActualPoint.IMCNoExceptionActualPoint.reference_clear choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after next_records Domain Current.
 have RefReset:is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true by rewrite(ActualReferenceReset.ActualReferenceReset.reference_reset_equal(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)).
 have Read:=ReferenceIMLoadNoExceptionReadValid.ReferenceIMLoadNoExceptionReadValid.selected_read_valid(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)n Bound Selected Clear RefReset.
 have ReadActive:is_zero(Store.acc 8781%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false by rewrite Read.
 exact(IMCActualReadStrictDataHead.IMCActualReadStrictDataHead.actual_head choices inputs initial before after records Initialize Along Domain Past Link Evaluate ReadActive Reset).
Qed.
End IMCSelectedLoadStrictDataHead.
