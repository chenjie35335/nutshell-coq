From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution
 MemoryReportFlagStep MemoryReportLatestHistory MemoryReportAddressHistory MemoryReportWidthHistory MemoryReportStoreDataHistory.
Module MemoryReportFullPacketHistory.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Import ActualFlatEdgeView ActualRegisterLane.
Definition recorded (read:bool) packet store :=
 MemoryReportAddressHistory.MemoryReportAddressHistory.recorded packet store /\
 MemoryReportWidthHistory.MemoryReportWidthHistory.recorded read packet store /\
 MemoryReportStoreDataHistory.MemoryReportStoreDataHistory.recorded read packet store.
(* Both fields belong to one actual request, rather than separate witnesses. *)
Theorem origin choices read init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 forall phase previous sample states (view:edge_view choices phase previous sample states),
 ProtocolRun.execute choices start xs previous ->
 Store.acc (MemoryReportFlagStep.MemoryReportFlagStep.reg read) (lane_store view) = [::true] ->
 exists packet, MemoryReportLatestHistory.MemoryReportLatestHistory.latest choices read start xs previous packet /\
 recorded read packet (lane_store view).
Proof.
 refine (MemoryReportLatestHistory.MemoryReportLatestHistory.origin choices read (recorded read) _ _ _ init start xs).
 - move=> phase previous sample states view Source. unfold recorded; split; last split.
   + exact (MemoryReportAddressHistory.MemoryReportAddressHistory.capture read view Source).
   + exact (MemoryReportWidthHistory.MemoryReportWidthHistory.capture read view Source).
   + exact (MemoryReportStoreDataHistory.MemoryReportStoreDataHistory.capture read view Source).
 - move=> packet phase previous sample states view Quiet [Address [Width Data]]. unfold recorded; split; last split.
   + exact (MemoryReportAddressHistory.MemoryReportAddressHistory.keep view packet Quiet Address).
   + exact (MemoryReportWidthHistory.MemoryReportWidthHistory.keep read view packet Quiet Width).
   + exact (MemoryReportStoreDataHistory.MemoryReportStoreDataHistory.keep read view packet Quiet Data).
 - move=> packet phase previous sample states view old Root [Address [Width Data]]. unfold recorded; split; last split.
   + exact (MemoryReportAddressHistory.MemoryReportAddressHistory.carry view packet old Root Address).
   + exact (MemoryReportWidthHistory.MemoryReportWidthHistory.carry read view packet old Root Width).
   + exact (MemoryReportStoreDataHistory.MemoryReportStoreDataHistory.carry read view packet old Root Data).
Qed.
Print Assumptions origin.
End MemoryReportFullPacketHistory.
