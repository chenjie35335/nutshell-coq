From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingOwnerEpochTrap EXMemoryRetainedOwnerStable EXMemoryRetainedOrigin
 PipelineEmptyWBTokenNoFlush DUTLSURequestProperties DUTMemoryLegalRequestOrigin DUTLSURequestOwner
 DUTLSUHealthyNoTrap EXMemoryRequestPipelineOwner IMNoExceptionMemoryReachedPoint
 DUTLSUIMCLegalIdleStrictRun BareDTLBIdleFaultIMCLegalStrictRun DUTLSUPFRoute.
Module IMCExceptionEpochAlignment.
Import ActualRegisterLane.ActualRegisterLane ActualFlatEdgeView.ActualFlatEdgeView.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import EXMemoryPendingOwnerEpochTrap.EXMemoryPendingOwnerEpochTrap.
Import EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.
Import LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts TE.vtyp Store.acc.
Definition aligned (s:Store.t) :=
 Store.acc 44972%num s=[::false] /\ Store.acc 44971%num s=[::false].

(* In the first interrupted epoch, the source either launches the
   aligned request or still holds its recorded EX owner. Neither
   argument invokes the previous no-trap hypothesis. *)
Theorem owned_aligned q choices inputs initial k states tokens stores entry labels cache query output phase previous edge_inputs
 (view:edge_view choices phase previous edge_inputs states) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
   (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial (samples inputs) k states tokens stores entry labels cache query output ->
 Store.acc 44938%num (lane_store view)=zeros 3 ->
 owned (view_state view) tokens entry ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.memory_window (lane_store view) ->
 exists id, EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id /\
   Store.acc 7967%num (lane_store view)=from_nat 3 1 /\ aligned (lane_store view).
Proof.
 move=> Init Along History Idle Owned Window.
 have Valid:=actual_validity q choices initial (samples inputs) k states tokens stores entry labels cache query output phase previous edge_inputs view History.
 destruct Window as [Request|Busy].
 - have [id Slot]:=DUTLSURequestOwner.DUTLSURequestOwner.idle_request_has_ex_owner view tokens Valid Idle Request.
   exists id. split;first exact Slot. split.
   + exact(DUTMemoryLegalRequestOrigin.DUTMemoryLegalRequestOrigin.idle_request_fu_one view Idle Request).
   + exact(DUTLSURequestProperties.DUTLSURequestProperties.request_implies_aligned view Request).
 - have [e [id [Entry [Captured [Slot WB]]]]]:=Owned Busy.
   have [Flush _]:=PipelineEmptyWBTokenNoFlush.PipelineEmptyWBTokenNoFlush.no_wb_token_no_flush view tokens Valid WB.
   have Witness:=EXMemoryRetainedOrigin.EXMemoryRetainedOrigin.current_capture_witness _ _ _ _ _ _ _ _ _ _ _ _ _ History e Entry.
   have Reached:=EXMemoryRetainedOrigin.EXMemoryRetainedOrigin.current_capture_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History e Entry.
   have [FU [_ [Read [Write _]]]]:=EXMemoryRetainedOwnerStable.EXMemoryRetainedOwnerStable.owner_preserves_alignment
     q choices inputs initial k states tokens stores entry labels cache query output phase previous edge_inputs view e id Init Along History Witness Reached Captured Slot Flush.
   exists id. exact (conj Slot (conj FU (conj Read Write))).
Qed.

Section Run.
Context choices input_samples initial
 (Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
   (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(samples input_samples))true=Some initial).
Local Notation whole := (samples input_samples).
Hypothesis Along:lo_assumptions_along choices input_samples.
Hypothesis Legal:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole.

Theorem owned_window q source :
 EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.actual_execution q choices initial whole source ->
 owned (view_state (actual choices source)) (tokens choices source) (entry choices source) ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.memory_window (lane_store (actual choices source)) ->
 Store.acc 42680%num (lane_store (actual choices source))=[::false].
Proof.
 move=>Run Owned Window.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace q choices initial whole
   (cycle choices source) (previous choices source) (inputs choices source) (states choices source) (actual choices source)
   (tokens choices source) (stores choices source) (entry choices source) (labels choices source)
   (cache choices source) (query choices source) (output choices source) Run.
 pose view:=actual choices source.
 have Reached:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _
   History (view_state view) (view_root view).
 have [current [records [Execution [_ Same]]]]:=IMNoExceptionMemoryReachedPoint.IMNoExceptionMemoryReachedPoint.recover
   choices input_samples initial _ _ Init Reached.
 change (lane_store view=lane_store (actual choices current)) in Same.
 have Idle:=DUTLSUIMCLegalIdleStrictRun.DUTLSUIMCLegalIdleStrictRun.actual_idle choices _ initial whole Init Legal current records Execution.
 have [_ [Load Store]]:=BareDTLBIdleFaultIMCLegalStrictRun.BareDTLBIdleFaultIMCLegalStrictRun.actual_idle_fault_zero
   choices _ initial whole Init Legal current records Execution.
 have ClearL:is_zero (Store.acc 1055%num (lane_store view))=true.
 { rewrite Same (DUTLSUPFRoute.DUTLSUPFRoute.alias_1055 (actual choices current))
     (DUTLSUPFRoute.DUTLSUPFRoute.alias_3643 (actual choices current)) Load. reflexivity. }
 have ClearS:is_zero (Store.acc 1053%num (lane_store view))=true.
 { rewrite Same (DUTLSUPFRoute.DUTLSUPFRoute.alias_1053 (actual choices current))
     (DUTLSUPFRoute.DUTLSUPFRoute.alias_3642 (actual choices current)) Store. reflexivity. }
 have Outer:Store.acc 44938%num (lane_store view)=zeros 3 by rewrite Same.
 have [id [Slot [FU [Read Write]]]]:=owned_aligned q choices input_samples initial _ _ _ _ _ _ _ _ _ _ _ _ view
    Init Along History Outer Owned Window.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 exact(DUTLSUHealthyNoTrap.DUTLSUHealthyNoTrap.same_owner_fault_flags_no_trap choices _ _ _ _ _ _ view id
   Origin Slot FU ltac:(by rewrite Write) ltac:(by rewrite Read) ClearL ClearS).
Qed.

(* Each interrupted busy epoch identifies the first faulty source.
   The previous theorem contradicts precisely that source. *)
Theorem epoch_safe q finish : ~ current_epoch_trap q choices initial whole finish.
Proof.
 move=>[n [source [next [Step [_ [Owned [Trap [Window _]]]]]]]].
 have Run:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_left_execution q choices initial whole source next Step.
 rewrite (owned_window q source Run Owned Window) in Trap. discriminate Trap.
Qed.

(* This is the existing memory-layer interface. A synchronous
   misalignment may trap when neither 105 nor 45243 is active, and
   older records in the queue can remain present. *)
Theorem reached_window k source :
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole k source ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.memory_window source ->
 is_zero (Store.acc 42680%num source)=true.
Proof.
 move=> Reached Window.
 have [current [records [Execution [_ Same]]]]:=IMNoExceptionMemoryReachedPoint.IMNoExceptionMemoryReachedPoint.recover
   choices input_samples initial k source Init Reached.
 have Run:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.actual_execution choices initial whole current records Execution.
 have [Owned|Trap]:=pending_owned_or_current_epoch_trap MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue
   choices input_samples initial (cycle choices current) (previous choices current) (inputs choices current) (states choices current)
   (actual choices current) (tokens choices current) (stores choices current) (entry choices current) (labels choices current)
   (cache choices current) (query choices current) (output choices current) Init Along Run.
 - rewrite Same in Window |- *. by rewrite (owned_window _ current Run Owned Window).
 - exact(False_ind _ (epoch_safe _ _ Trap)).
Qed.
Theorem memory_windows :
 MemoryProofSupportLayers.MemoryProofSupportLayers.memory_no_trap_run choices input_samples initial.
Proof. move=>k source Reached Window _. exact(reached_window k source Reached Window). Qed.
End Run.
Print Assumptions owned_aligned.
Print Assumptions owned_window.
Print Assumptions epoch_safe.
Print Assumptions memory_windows.
End IMCExceptionEpochAlignment.
