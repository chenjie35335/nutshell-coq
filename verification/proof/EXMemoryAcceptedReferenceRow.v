From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryAcceptedOwnerTiming EXMemoryCapturedInstructionRow ReferenceMemoryForwardValidDUTRows EXMemoryReportJointKinds.
Module EXMemoryAcceptedReferenceRow.
Section Accepted.
Context (q:MemoryQueueControlEdge.MemoryQueueControlEdge.queue)(choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (inputs:seq(VarOrder.T*seq bits))(initial:LoCircuit.LoCircuit.circuit_state)(k:nat)
 (older:LoCircuit.LoCircuit.circuit_state)(edge_inputs:seq(VarOrder.T*bits))(states:LoCircuit.LoCircuit.circuit_state)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs states)
 (tokens:EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens)(stores:nat->option Store.t)
 (entry:option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture)(labels:seq(option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture))
 (cache query output:option EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture).
Hypothesis Initialize:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Support:MemoryProofSupportLayers.MemoryProofSupportLayers.memory_no_trap_run choices inputs initial.
Hypothesis E:EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older edge_inputs states view tokens stores entry labels cache query output.
Hypothesis Accepted:is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Theorem accepted_reference_row:
 exists e owner issue r,entry=Some e /\ EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some owner /\ stores owner=Some issue /\
 List.In r ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors /\
 ReferenceMemoryForwardValidRows.ReferenceMemoryForwardValidRows.row_write r=EXMemoryReportJointKinds.EXMemoryReportJointKinds.queue_write q /\
 andB(low 32(Store.acc 8378%num issue))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r.
Proof.
 have[e[owner[issue Details]]]:=EXMemoryAcceptedOwnerTiming.EXMemoryAcceptedOwnerTiming.accepted_current_owner q choices inputs initial k older edge_inputs states view tokens stores entry labels cache query output Initialize Along Support E Accepted.
 destruct Details as[Entry[Token[Recorded[Slot[WB[State[Response[Query[Output Prev]]]]]]]]].
 destruct Prev as[n[oldest[sample0[ptokens[pstores[pentry[plabels[pcache[pquery[poutput[before[Cycle[Previous Incomplete]]]]]]]]]]]]].
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output History.
 have Cache:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache q choices k states tokens stores entry labels cache query output Pipeline.
 have Queue:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.projects_same_queue q choices k states tokens stores entry labels cache Cache.
 have Joint:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.projects_same_joint q choices k states tokens stores entry labels Queue.
 have KindQ:=EXMemoryReportJointKinds.EXMemoryReportJointKinds.accepted_capture_kind q choices k (LoFormalExpr.LoFormalExpr.Cycle n)(LoFormalExpr.LoFormalExpr.Cycle k)oldest sample0 older edge_inputs states tokens stores entry before view Joint Accepted e Entry.
 have[d[Member[Pattern KindD]]]:=EXMemoryCapturedInstructionRow.EXMemoryCapturedInstructionRow.same_trace_capture_row q choices inputs initial k states tokens stores entry labels cache query output e owner issue Initialize Along History Entry Token Recorded.
 have[r[Reference[Mask[Literal Kind]]]]:=ReferenceMemoryForwardValidDUTRows.ReferenceMemoryForwardValidDUTRows.dut_row_has_reference d Member.
 exists e,owner,issue,r. split;first exact Entry. split;first exact Token. split;first exact Recorded. split;first exact Reference. split.
 - by rewrite -KindD KindQ in Kind.
 - by rewrite -Mask -Literal.
Qed.
End Accepted.
Print Assumptions accepted_reference_row.
End EXMemoryAcceptedReferenceRow.
