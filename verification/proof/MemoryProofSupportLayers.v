From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require MemoryProofSupportDomain ReferenceMemoryWidthFromMask.
Module MemoryProofSupportLayers.
Definition memory_window (source:Store.t):Prop:=
 is_zero(Store.acc 105%num source)=false \/is_zero(Store.acc 45243%num source)=false.
(* No global reset assumption: a reset cycle is outside this trap condition. *)
Definition memory_no_trap_run choices inputs initial:Prop:=
 forall k source,DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k source ->
 memory_window source ->is_zero(Store.acc 2%num source)=true ->is_zero(Store.acc 42680%num source)=true.
Definition ordinary_memory_word (word:bits):Prop:=
 exists d,List.In d DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors /\
 andB(low 32 word)(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask d)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal d.
(* Only actual ordinary-memory captures need this further decode layer.
   CSR and other instruction captures are unrestricted by this predicate. *)
Definition uninterrupted_memory_captures choices inputs initial:Prop:=
 forall k source,DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k source ->
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices k false source ->
 ordinary_memory_word(Store.acc 3388%num source) ->MemoryProofSupportDomain.MemoryProofSupportDomain.decode_clear source.
Theorem no_trap_current q choices inputs initial k states tokens stores entry labels cache query output phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states):
 memory_no_trap_run choices inputs initial ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 memory_window(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=> Domain History Window Reset. apply(Domain k);[|exact Window|exact Reset].
 exact(EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)).
Qed.
Theorem strong_normal_implies_memory_no_trap choices inputs initial:
 MemoryProofSupportDomain.MemoryProofSupportDomain.normal_run choices inputs initial ->memory_no_trap_run choices inputs initial.
Proof. move=> Domain k source Reached Window Reset. exact(proj2(Domain k source Reached)). Qed.
Print Assumptions no_trap_current.
End MemoryProofSupportLayers.
