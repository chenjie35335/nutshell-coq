From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryTraceQueueLegal EXMemoryCapturedInstructionKind DUTMemoryFunctionSelectedKindRequest
 ReferenceMemoryForwardValidDUTRows EXFunctionHistoryRaw EXMemoryReportJointKinds.
Module EXMemoryQueuedReceiptReferenceRow.









Theorem same_queue_capture_directions q choices k states tokens stores entry labels:
 EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices k states tokens stores entry labels ->
 List.Forall(fun label=>forall captured,label=Some captured ->EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured=EXMemoryReportJointKinds.EXMemoryReportJointKinds.queue_write q)labels.
Proof.
 move=>History. induction History as
 [initial_inputs initial k inputs states view Initialize Run |
 k older i0 s0 i1 s1 tokens stores entry labels v0 v1 History IH Run].
 - constructor.
 - apply EXMemoryReportQueueWitness.EXMemoryReportQueueWitness.advance_forall;first exact IH.
   move=>Enqueue captured At.
   have Active:is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store v1))=false.
   { apply EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.lsb_true_nonzero. exact Enqueue. }
   have Joint:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.history_next choices k older i0 s0 i1 s1 tokens stores entry v0 v1
   (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.projects_same_joint _ _ _ _ _ _ _ _ History)Run.
   exact(EXMemoryReportJointKinds.EXMemoryReportJointKinds.accepted_capture_kind q choices k.+1
   (LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1
   (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)
   (EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store v0)stores)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)v0 v1 Joint Active captured At).
Qed.
Theorem queued_receipt_reference_row q choices inputs initial k states tokens stores entry labels cache query output captured:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 List.In(Some captured)labels ->
 exists owner issue r,EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner /\stores owner=Some issue /\
 List.In r ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors /\
 ReferenceMemoryForwardValidRows.ReferenceMemoryForwardValidRows.row_write r=EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured /\
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured=EXMemoryReportJointKinds.EXMemoryReportJointKinds.queue_write q /\
 andB(low 32(Store.acc 8378%num issue))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r.
Proof.
 move=>Initialize Along Trace Member.
 have Legal:=EXMemoryTraceQueueLegal.EXMemoryTraceQueueLegal.same_trace_legal_labels
 q choices inputs initial k states tokens stores entry labels cache query output Initialize Along Trace captured Member.
 destruct Legal as[owner[issue[d[Token[At[DM[Function[Pattern Width]]]]]]]].
 have Queue:=EXMemoryTraceQueueLegal.EXMemoryTraceQueueLegal.same_queue_history _ _ _ _ _ _ _ _ _ _ _ _ _ Trace.
 have[Age Witness]:=EXMemoryReportQueueWitness.EXMemoryReportQueueWitness.actual_capture_member q choices k states tokens stores entry labels captured Queue Member.
 have Directions:=same_queue_capture_directions q choices k states tokens stores entry labels Queue.
 have Direction: EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured=EXMemoryReportJointKinds.EXMemoryReportJointKinds.queue_write q.
 { have Pointwise:=proj1(List.Forall_forall _ _)Directions. exact(Pointwise(Some captured)Member captured Logic.eq_refl). }
 have Labels:=EXMemoryTraceQueueLegal.EXMemoryTraceQueueLegal.same_trace_labels_reached _ _ _ _ _ _ _ _ _ _ _ _ _ Trace.
 have All:=proj1(List.Forall_forall(EXMemoryReportJointExecution.EXMemoryReportJointExecution.captures_reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))labels)Labels.
 have Reached:=All(Some captured)Member captured Logic.eq_refl.
 have IdleSource:=EXMemoryCapturedInstructionKind.EXMemoryCapturedInstructionKind.reached_outer_idle choices inputs initial _ _ Initialize Along Reached.
 have OwnerAge:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.witnessed_token_bound choices stores captured owner Witness Token.
 destruct Witness as[older[source_inputs[source_states[source_tokens[origin[source_view[Origin[Same[SourceToken[Maps Gate]]]]]]]]]].
 have EX:EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token source_tokens=Some owner by rewrite -SourceToken.
 have SourceAt:origin owner=Some issue by rewrite -(Maps owner OwnerAge).
 have Idle:Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view)=[::false;false;false]by rewrite -Same.
 have[_ Observed]:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_raw_functions choices(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle captured)source_states source_tokens origin Origin
 (ActualFlatEdgeView.ActualFlatEdgeView.view_state source_view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root source_view)owner EX.
 rewrite SourceAt in Observed. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Observed.
 have Kind:=DUTMemoryFunctionSelectedKindRequest.DUTMemoryFunctionSelectedKindRequest.capture_gate_kind source_view captured Same Gate Idle.
 change(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured=nth false(LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 7966%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view)))3)in Kind.
 rewrite Observed ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent Function in Kind.
 change(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured=ReferenceMemorySelectedKind.ReferenceMemorySelectedKind.store_kind d)in Kind.
 have[r[RM[Mask[Literal RefKind]]]]:=ReferenceMemoryForwardValidDUTRows.ReferenceMemoryForwardValidDUTRows.dut_row_has_reference d DM.
 exists owner,issue,r. split;first exact Token. split;first exact At. split;first exact RM. split.
 - by rewrite RefKind -Kind.
 - split;first exact Direction. by rewrite -Mask -Literal.
Qed.
Print Assumptions same_queue_capture_directions.
Print Assumptions queued_receipt_reference_row.
End EXMemoryQueuedReceiptReferenceRow.
