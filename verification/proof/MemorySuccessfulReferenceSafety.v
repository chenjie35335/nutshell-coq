From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require EXMemoryRecordedReferenceReady EXMemoryPendingFlowExecution.
Module MemorySuccessfulReferenceSafety.
(* This semantic support predicate is local to a successfully reported owner's
   reference observation. It does not require an empty/full queue, a reference
   valid bit, a token equality, bare mode, RV64, no CSR writes, or no stalls. *)
Definition safe_observation (issue store:Store.t) (r:ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selector):Prop :=
 ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked store=false /\
 (match ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.partner r with None=>True |Some _=>extract 11 7(low 32(Store.acc 8378%num issue))<>zeros 5 end) /\
 ReferenceMemoryForwardValidAddress.ReferenceMemoryForwardValidAddress.required_alignment(ReferenceMemoryForwardValidRows.ReferenceMemoryForwardValidRows.row_alignment r)store.
(* The support layer is restricted to an actual accepted report and its own
   checker observation within the proven completion window. Reset cancellation
   and all observations of other owners impose no condition here. *)
Definition successful_reference_run (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (initial:LoCircuit.LoCircuit.circuit_state)(whole:seq LoCircuit.LoCircuit.sample):Prop :=
 forall q k older edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs states)
 tokens stores entry labels cache query output,
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole k older edge_inputs states view tokens stores entry labels cache query output ->
 is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=true ->
 forall e owner issue,entry=Some e ->EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some owner ->stores owner=Some issue ->
 forall m past next_inputs next_states
 (next:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle m)past next_inputs next_states)
 nt ns ne nl nc nq no,
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole m past next_inputs next_states next nt ns ne nl nc nq no ->
 Nat.lt k m ->Nat.le m(Nat.add k 3) ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token nt=Some owner ->
 forall r,List.In r ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors ->
 ReferenceMemoryForwardValidRows.ReferenceMemoryForwardValidRows.row_write r=EXMemoryRecordedReferenceReady.EXMemoryRecordedReferenceReady.queue_write q ->
 andB(low 32(Store.acc 8378%num issue))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r ->
 safe_observation issue(ActualRegisterLane.ActualRegisterLane.lane_store next)r.
Section Edge.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem safe_same_owner_ready k tokens stores owner issue r q:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner -> stores owner=Some issue ->
 List.In r ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors ->
 ReferenceMemoryForwardValidRows.ReferenceMemoryForwardValidRows.row_write r=EXMemoryRecordedReferenceReady.EXMemoryRecordedReferenceReady.queue_write q ->
 andB(low 32(Store.acc 8378%num issue))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r ->
 safe_observation issue(ActualRegisterLane.ActualRegisterLane.lane_store view)r ->
 MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(ActualRegisterLane.ActualRegisterLane.lane_store view)=true.
Proof.
 move=> History Slot Recorded Member Kind Pattern[Unblocked[Legal Aligned]].
 exact(EXMemoryRecordedReferenceReady.EXMemoryRecordedReferenceReady.recorded_reference_ready view k tokens stores owner issue r q History Slot Recorded Member Kind Pattern Unblocked Legal Aligned).
Qed.
End Edge.
Print Assumptions safe_same_owner_ready.
End MemorySuccessfulReferenceSafety.
