From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMSelectedLoadActualOldHead MemoryOriginalPrefixLinkedLabels EXMemoryReportExecutionAncestorResetFacts.
Module IMSelectedLoadStrictDataHead.
Module Auto:=IMSelectedLoadActualOldHead.IMSelectedLoadActualOldHead.
Module Identity:=MemoryOriginalPrefixLinkedLabels.MemoryOriginalPrefixLinkedLabels.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module PF:=EXMemoryReportExecutionAncestorResetFacts.EXMemoryReportExecutionAncestorResetFacts.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module Load:=ReferenceIMLoadSelection.ReferenceIMLoadSelection.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module H:=LoadDataReceiptHistory.LoadDataReceiptHistory.
Module MQ:=MemoryQueueHistory.MemoryQueueHistory.
Module Data:=LoadDataQueueContents.LoadDataQueueContents.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Lemma erased_singleton records captured:H.erase records=[::Some captured] ->exists value,records=[::(Some captured,value)].
Proof.
 destruct records as[|[tag value]tail];move=>Equal;first discriminate Equal.
 cbn[H.erase map fst]in Equal. injection Equal as Label Rest. subst tag.
 destruct tail as[|item tail];last discriminate Rest.
 exists value. reflexivity.
Qed.
(* Head shape and its WB owner are CONCLUSIONS of the actual sameS path.
   Prefix ghost identity transports the automatic memory singleton to the
   exact supplied predecessor; no head/token/data equation is a premise. *)
Theorem actual_head choices inputs initial before after records n:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->n<7 ->
 is_zero(Store.acc(Load.guard n)(A.lane_store(P.actual choices after)))=false ->is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))=true ->
 exists owner issue captured value,records=[::(Some captured,value)] /\J.capture_token captured=Some owner /\T.wb_token(P.tokens choices before)=Some owner /\P.stores choices after owner=Some issue.
Proof.
 move=>Initialize Along Domain Past Link Evaluate Bound Selected Reset.
 pose next_records:=H.advance(MQ.event_of Q.LoadQueue(V.view_state(P.actual choices after)))(P.entry choices after)(Data.payload(V.view_state(P.actual choices after)))records.
 have Current:S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after next_records:=S.next choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records Past Link Evaluate.
 have[owner[issue[captured[prior[OldLink[Singleton[Token[Checker At]]]]]]]]:=Auto.actual_old_head choices inputs initial after next_records n Initialize Along Domain Current Bound Selected Reset.
 have Labels:=Identity.shared_actual_target_labels Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before prior after Link OldLink.
 have Erased:=S.erased_labels choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records Past.
 rewrite Labels Singleton in Erased.
 have[value Records]:=erased_singleton records captured Erased.
 have WB:=PF.checker_next_has_previous_wb Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after owner Link Checker.
 exists owner,issue,captured,value. exact(conj Records(conj Token(conj WB At))).
Qed.
Print Assumptions actual_head.
End IMSelectedLoadStrictDataHead.
