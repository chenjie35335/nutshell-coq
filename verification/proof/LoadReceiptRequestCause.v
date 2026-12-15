From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require LoadDataReceiptHistory EXMemoryQueuedReceiptReferenceRow EXMemoryCapturedAddress EXMemoryTraceQueueLegal.
Module LoadReceiptRequestCause.














Definition request_sum issue:=LoFirrtl.addB_ext(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8326%num issue))(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8323%num issue)).
Definition linked_request stores captured:Prop:=exists owner issue descriptor reference,
 NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner /\stores owner=Some issue /\
 Store.acc 8337%num issue=from_nat 3 1 /\
 List.In descriptor NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors /\
 firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 8336%num issue)=from_nat 7(NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.function_tag descriptor) /\
 andB(low 32(Store.acc 8378%num issue))(NutProof.ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask descriptor)=NutProof.ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal descriptor /\
 List.In reference NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors /\ReferenceMemoryForwardValidRows.ReferenceMemoryForwardValidRows.row_write reference=false /\
 andB(low 32(Store.acc 8378%num issue))(NutProof.ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask reference)=NutProof.ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal reference /\
 NutProof.DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(request_sum issue) /\
 low 3(NutProof.DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured)=low 3(request_sum issue).
Theorem actual_member_request choices inputs initial k states tokens stores entry records cache query output captured value:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.history choices k states tokens stores entry records ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry(NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.erase records)cache query output ->
 List.In(Some captured,value)records ->linked_request stores captured.
Proof.
 move=>Initialize Along History Trace Member.
 have MemberLabel:List.In(Some captured)(NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.erase records).
 { unfold NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.erase. change(List.In(fst(Some captured,value))(map fst records)). apply List.in_map. exact Member. }
 have[owner[issue[reference[Token[At[ReferenceMember[ReferenceWrite[Direction ReferencePattern]]]]]]]]:=
 EXMemoryQueuedReceiptReferenceRow.EXMemoryQueuedReceiptReferenceRow.queued_receipt_reference_row NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial k states tokens stores entry(NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.erase records)cache query output captured Initialize Along Trace MemberLabel.
 change(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured=false)in Direction.
 have Legal:=NutProof.EXMemoryTraceQueueLegal.EXMemoryTraceQueueLegal.same_trace_legal_labels NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial k states tokens stores entry(NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.erase records)cache query output Initialize Along Trace captured MemberLabel.
 destruct Legal as[other_owner[other_issue[descriptor[OtherToken[OtherAt[DescriptorMember[Function[Pattern Width]]]]]]]].
 rewrite Token in OtherToken. injection OtherToken as OwnerSame. subst other_owner.
 rewrite At in OtherAt. injection OtherAt as IssueSame. subst other_issue.
 have Queue:=NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.erase_history choices k states tokens stores entry records History.
 have[Age Witness]:=NutProof.EXMemoryReportQueueWitness.EXMemoryReportQueueWitness.actual_capture_member NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices k states tokens stores entry(NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.erase records)captured Queue MemberLabel.
 have Labels:=NutProof.EXMemoryTraceQueueLegal.EXMemoryTraceQueueLegal.same_trace_labels_reached NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry(NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.erase records)cache query output Trace.
 have All:=proj1(List.Forall_forall(NutProof.EXMemoryReportJointExecution.EXMemoryReportJointExecution.captures_reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))(NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.erase records))Labels.
 have Reached:=All(Some captured)MemberLabel captured Logic.eq_refl.
 have[FU Address]:=EXMemoryCapturedAddress.EXMemoryCapturedAddress.witnessed_address choices inputs initial stores captured owner issue Initialize Along Witness Reached Token At.
 have Low:low 3(NutProof.DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured)=low 3(request_sum issue).
 { rewrite Address NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. exact(low_low _ (erefl true:3<=39)). }
 unfold linked_request. exists owner,issue,descriptor,reference.
 split;first exact Token. split;first exact At. split;first exact FU.
 split;first exact DescriptorMember. split;first exact Function. split;first exact Pattern.
 split;first exact ReferenceMember. split;first by rewrite ReferenceWrite Direction.
 split;first exact ReferencePattern. split;[exact Address|exact Low].
Qed.
(* The physical head is classified internally. A still-unlabelled record is
   exposed as a case, rather than assumed away or identified with a request. *)
Theorem actual_head_cases choices inputs initial k states tokens stores entry records cache query output:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.history choices k states tokens stores entry records ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry(NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.erase records)cache query output ->
 records=[::] \/exists label value tail,records=(label,value)::tail /\
 match label with None=>True|Some captured=>linked_request stores captured end.
Proof.
 move=>Initialize Along History Trace.
 destruct records as[|[label value]tail];first by left.
 right. exists label,value,tail. split;first reflexivity.
 destruct label as[captured|];last exact I.
 exact(actual_member_request choices inputs initial k states tokens stores entry((Some captured,value)::tail)cache query output captured value Initialize Along History Trace(or_introl Logic.eq_refl)).
Qed.
Print Assumptions actual_head_cases.
End LoadReceiptRequestCause.
