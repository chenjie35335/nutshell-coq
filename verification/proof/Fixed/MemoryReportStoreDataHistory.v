From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerWiring
 MemoryDataHistory MemoryDataAddressCapture MemoryReportFlagStep MemoryReportRequestHistory.
Module MemoryReportStoreDataHistory.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module H := MemoryDataHistory.MemoryDataHistory.
Module B := MemoryDataAddressCapture.MemoryDataAddressCapture.Bindings.
Import ActualFlatEdgeView ActualRegisterLane.
Definition recorded (read:bool) packet store :=
 if read then True else
 C.fit (Fuint 64) (Store.acc 7%num store) = C.fit (Fuint 64) (Store.acc 95%num packet).
Lemma data_pending : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 7%num) nut_pending.
Proof. rewrite /nut_pending -indexed_pending_exact. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Lemma capture (read:bool) {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 H.issue read (lane_store view) -> recorded read (lane_store view) (C.next_registers (view_state view)).
Proof.
 move=> [Normal Source].
 have [_ Next] := MemoryDataAddressCapture.MemoryDataAddressCapture.Capture.actual_payload_capture view Normal.
 destruct read.
 - exact I.
 - change (is_zero (Store.acc 1835%num (lane_store view)) = true /\
   is_zero (Store.acc 1852%num (lane_store view)) = false) in Source.
   destruct Source as [NoRead Write]. rewrite Write in Next.
   unfold recorded. rewrite Next CheckerWiring.fitted_twice. reflexivity.
Qed.
Lemma keep (read:bool) {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) packet :
 H.quiet (lane_store view) -> recorded read packet (lane_store view) ->
 recorded read packet (C.next_registers (view_state view)).
Proof.
 destruct read; first (move=> _ _; exact I).
 move=> [Normal [NoRead NoWrite]] Saved.
 have [_ Next] := MemoryDataAddressCapture.MemoryDataAddressCapture.Capture.actual_payload_capture view Normal.
 rewrite NoWrite in Next.
 unfold recorded in *. rewrite Next CheckerWiring.fitted_twice. exact Saved.
Qed.
Lemma carry (read:bool) {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) packet old :
 C.state_at [::] previous = Some old -> recorded read packet (C.next_registers old) -> recorded read packet (lane_store view).
Proof.
 destruct read; first (move=> _ _; exact I).
 move=> Root Saved.
 have Current := lane_current_carry view (B.reg B.Data) (B.width B.Data) (B.clock B.Data)
 (B.decl_prefix B.Data) (B.decl_suffix B.Data) old Root (B.decl_split B.Data)
 (B.decl_after B.Data) data_pending.
 change (Store.acc 7%num (lane_store view) = Store.acc 7%num (C.next_registers old)) in Current.
 unfold recorded in *. by rewrite Current.
Qed.
Theorem origin choices read init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 forall phase previous sample states (view:edge_view choices phase previous sample states),
 ProtocolRun.execute choices start xs previous ->
 Store.acc (MemoryReportFlagStep.MemoryReportFlagStep.reg read) (lane_store view) = [::true] ->
 exists packet, MemoryReportRequestHistory.MemoryReportRequestHistory.requested choices read start xs packet /\
 recorded read packet (lane_store view).
Proof.
 refine (MemoryReportRequestHistory.MemoryReportRequestHistory.origin choices read (recorded read) _ _ _ init start xs).
 - move=> phase previous sample states view Source. exact (capture read view Source).
 - move=> packet phase previous sample states view Quiet Saved. exact (keep read view packet Quiet Saved).
 - move=> packet phase previous sample states view old Root Saved. exact (carry read view packet old Root Saved).
Qed.
Print Assumptions capture.
Print Assumptions keep.
Print Assumptions carry.
Print Assumptions origin.
End MemoryReportStoreDataHistory.
