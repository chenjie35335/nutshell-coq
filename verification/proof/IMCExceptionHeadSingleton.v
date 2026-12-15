From NutProof Require IMCExceptionQueueCapacity.
From NutProof Require FrontendIMCLegalInstructionDomain.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryAcceptedQueueHold EXMemoryReportExecutionAncestorFacts DUTMemoryReportCooldownPrefix EXMemoryAcceptedNoEarlyReference MemoryQueueReferenceHold.
Module IMCExceptionHeadSingleton.
Definition point_store {choices}(p:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Store.t:=ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices p).
Definition point_normal {choices}q(p:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):bool:=MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices p))).
Section Supported.
Context(q:MemoryQueueControlEdge.MemoryQueueControlEdge.queue)(choices:LoFormalExpr.LoFormalExpr.invalid_choices)(inputs:seq(VarOrder.T*seq bits))(initial:LoCircuit.LoCircuit.circuit_state).
Hypothesis Initialize:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Domain:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
Context (limit:nat).
Hypothesis Prior:IMCExceptionEventHistory.IMCExceptionEventHistory.prefix choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) limit.
Theorem report_singleton p captured:
 Nat.le (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices p) limit ->
 EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.actual_execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)p ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices p=Some captured ->Store.acc 45243%num(point_store p)=from_nat 2 2 ->point_normal q p=true ->
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid q)(point_store p)=[::true] ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices p=[::Some captured] /\ is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(point_store p))=false.
Proof.
 destruct p as[k older i0 s0 v0 tok origin ent queued credit pending buffered].
 cbn[point_store point_normal EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.actual_execution]. move=> Known E Entry Mode Normal Input.
 have[items Events]:=MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.execution_has_events _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
 have Singleton:=IMCExceptionQueueCapacity.IMCExceptionQueueCapacity.supported_input_singleton q choices inputs initial k older i0 s0 v0 tok origin ent queued credit pending buffered Initialize Along items Domain limit Prior Known Events Mode Normal Input.
 have Accepted:=IMCExceptionQueueCapacity.IMCExceptionQueueCapacity.supported_input_accepted q choices inputs initial k older i0 s0 v0 tok origin ent queued credit pending buffered Initialize Along items Domain limit Prior Known Events Mode Input.
 change(ent=Some captured)in Entry. rewrite Entry in Singleton. exact(conj Singleton Accepted).
Qed.
End Supported.
End IMCExceptionHeadSingleton.
