From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXSupportedMemoryIssueHistory EXMemoryPendingFlowExecution EXMemoryRequestPipelineExecution
 DUTQueuePacketExecutionPrefixes DUTQueueOriginView LoadSynchronizedReceiptExecution.
From NutProof Require IMCExceptionSystemPacketHistory IMCExceptionCursorLedger.
Module IMCExceptionReachedPacket.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionSystemPacketHistory.IMCExceptionSystemPacketHistory.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Local Opaque Store.acc TE.vtyp lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.

(* Replay the actual prefix ending at the issue edge. The queue position
   is part of the witness, so that the very same selected input supplies
   both the captured fields and its reachable-state certificate. *)
Section Actual.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq(VarOrder.T*seq bits)) (initial:LoCircuit.LoCircuit.circuit_state).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let reset_sample:=head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports) whole.
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
 1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial.

Theorem reached_with_pc ex records owner :
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole ex records ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token (tokens choices ex)=Some owner ->
 exists id source,
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole id source /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices id false source /\
 Store.acc 7676%num (wires ex)=low 39 (Store.acc 3387%num source) /\
 packet source (wires ex).
Proof.
 move=>Run Slot.
 have Actual:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.actual_execution
   choices initial whole ex records Run.
 have Trace:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace
    MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole
    (cycle choices ex) (previous choices ex) (inputs choices ex) (states choices ex) (actual choices ex)
    (tokens choices ex) (stores choices ex) (entry choices ex) (labels choices ex)
    (cache choices ex) (query choices ex) (output choices ex) Actual.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline
    _ _ _ _ _ _ _ _ _ _ _ _ _ Trace.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin
    _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have [store At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store
    _ _ _ _ _ Origin owner Slot.
 have [Reached Active]:=EXSupportedMemoryIssueHistory.EXSupportedMemoryIssueHistory.same_trace_recorded_sources
    _ _ _ _ _ _ _ _ _ _ _ _ _ Trace owner store At.
 destruct Reached as [prefix [future [final [state [Split [Length [Executed [Root Same]]]]]]]].
 destruct prefix as [|first rest];first discriminate Length.
 have [last [origins [Past Sources]]]:=DUTQueuePacketExecutionPrefixes.DUTQueuePacketExecutionPrefixes.execute_nonempty
    choices reset_sample initial first rest final Init Executed.
 have [older [now [issue _]]]:=DUTQueueOriginView.DUTQueueOriginView.history_view _ _ _ _ Past.
 have Equal:state=view_state issue.
 { rewrite(view_root issue)in Root. by injection Root. }
 subst state.
 change(store=lane_store issue)in Same. rewrite Same in At,Active.
 have [id [source [position [Source [PC [_ [Capture Packet]]]]]]]:=issue_packet (actual choices ex)
    (tokens choices ex) (stores choices ex) owner issue origins Origin Slot At Past Active.
 have From:=Sources position id false source Source.
 have Extended:=EXMemoryRequestPipelineExecution.EXMemoryRequestPipelineExecution.reached_extend
    choices initial (first::rest) future id source From.
 exists id,source. split;last exact(conj Capture (conj PC Packet)). by rewrite Split.
Qed.
Theorem reached ex records owner :
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole ex records ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token (tokens choices ex)=Some owner ->
 exists id source,
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole id source /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices id false source /\
 packet source (wires ex).
Proof.
 move=>Run Slot.
 have [id [source [Reached [Capture [_ Packet]]]]]:=reached_with_pc ex records owner Run Slot.
 exists id,source. exact(conj Reached (conj Capture Packet)).
Qed.
End Actual.
End IMCExceptionReachedPacket.
