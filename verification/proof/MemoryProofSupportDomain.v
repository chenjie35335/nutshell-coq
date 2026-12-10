From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryRequestPipelineTrace.
Module MemoryProofSupportDomain.
(* These proof-side predicates are additional operating-domain conditions.
   They do not change the generated circuit, original inputs or assumptions. *)
Definition reset_off (source:Store.t):Prop:=is_zero(Store.acc 2%num source)=true.
Definition no_execution_trap (source:Store.t):Prop:=is_zero(Store.acc 42680%num source)=true.
Definition normal_run choices inputs initial:Prop:=
 forall k source,DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k source ->
 reset_off source /\ no_execution_trap source.
(* Capture-time conditions, rather than the IRQ status of a later EX/checker. *)
Definition decode_clear (source:Store.t):Prop:=
 is_zero(Store.acc 48349%num source)=true /\
 is_zero(Store.acc 48372%num source)=true /\
 (is_zero(extract 38 32(Store.acc 48389%num source))=true \/ is_zero(Store.acc 48350%num source)=false).
Definition uninterrupted_captures choices inputs initial:Prop:=
 forall k source,DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k source ->
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices k false source ->decode_clear source.
(* An optional first translation profile; no equality of DUT/reference data. *)
Definition bare_translation (source:Store.t):Prop:=
 extract 63 60(Store.acc 41867%num source)=zeros 4 /\
 extract 63 60(Store.acc 9650%num source)=zeros 4.
Definition bare_run choices inputs initial:Prop:=
 forall k source,DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k source ->bare_translation source.
Theorem normal_current q choices inputs initial k states tokens stores entry labels cache query output phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states):
 normal_run choices inputs initial ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 reset_off(ActualRegisterLane.ActualRegisterLane.lane_store view) /\no_execution_trap(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> Domain History. apply(Domain k).
 exact(EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)).
Qed.
Print Assumptions normal_current.
End MemoryProofSupportDomain.
