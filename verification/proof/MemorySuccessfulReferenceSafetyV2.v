From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require MemorySuccessfulReferenceSafety.
Module MemorySuccessfulReferenceSafetyV2.
Definition safe_observation:=MemorySuccessfulReferenceSafety.MemorySuccessfulReferenceSafety.safe_observation.
(* Actual reset at the future observation already drains the physical queue;
   that cancelled observation imposes no reference-decoding/alignment condition. *)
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
 MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state next))=true ->
 forall r,List.In r ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors ->
 ReferenceMemoryForwardValidRows.ReferenceMemoryForwardValidRows.row_write r=EXMemoryRecordedReferenceReady.EXMemoryRecordedReferenceReady.queue_write q ->
 andB(low 32(Store.acc 8378%num issue))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r ->
 safe_observation issue(ActualRegisterLane.ActualRegisterLane.lane_store next)r.
Theorem stronger_domain_implies_v2 choices initial whole:
 MemorySuccessfulReferenceSafety.MemorySuccessfulReferenceSafety.successful_reference_run choices initial whole ->
 successful_reference_run choices initial whole.
Proof.
 intros Strong q k older edge_inputs states view tokens stores entry labels cache query output E Accepted Normal e owner issue Entry Token At m past next_inputs next_states next nt ns ne nl nc nq no Future Lower Upper Slot FutureNormal r Member Kind Pattern.
 exact(Strong q k older edge_inputs states view tokens stores entry labels cache query output E Accepted Normal e owner issue Entry Token At m past next_inputs next_states next nt ns ne nl nc nq no Future Lower Upper Slot r Member Kind Pattern).
Qed.
Print Assumptions stronger_domain_implies_v2.
End MemorySuccessfulReferenceSafetyV2.
