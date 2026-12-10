From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require MemoryProofSupportLayers EXMemoryRequestPipelineTrace.
Module MemoryCompletionSupportLayer.
(* Only actual LSU completion cycles are restricted. Stalls, other FU/CSR
   cycles, privilege/translation settings and reset cancellation remain free. *)
Definition completing_lsu (source:Store.t):Prop:=
 is_zero(Store.acc 41573%num source)=false /\
 is_zero(Store.acc 8256%num source)=false /\
 is_zero(Store.acc 1297%num source)=true.
Definition completion_no_trap_run choices inputs initial:Prop:=
 forall k source,DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k source ->
 completing_lsu source ->is_zero(Store.acc 42680%num source)=true.
Theorem completion_no_trap_current q choices inputs initial k states tokens stores entry labels cache query output phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states):
 completion_no_trap_run choices inputs initial ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 completing_lsu(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 is_zero(Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=> Domain History Completing. apply(Domain k);last exact Completing.
 exact(EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)).
Qed.
Print Assumptions completion_no_trap_current.
End MemoryCompletionSupportLayer.
