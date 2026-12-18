From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerWiring
 MemoryDataHistory MemoryDataAddressCapture MemoryReportFlagStep MemoryReportRequestHistory.
Module MemoryReportAddressHistory.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module H := MemoryDataHistory.MemoryDataHistory.
Module B := MemoryDataAddressCapture.MemoryDataAddressCapture.Bindings.
Import ActualFlatEdgeView ActualRegisterLane.
Definition recorded packet store :=
 C.fit (Fuint 39) (Store.acc 9%num store) = C.fit (Fuint 39) (Store.acc 103%num packet).
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Lemma capture (read:bool) {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 H.issue read (lane_store view) -> recorded (lane_store view) (C.next_registers (view_state view)).
Proof.
 move=> [Normal Source].
 have [Next _] := MemoryDataAddressCapture.MemoryDataAddressCapture.Capture.actual_payload_capture view Normal.
 destruct read.
 - change (is_zero (Store.acc 1835%num (lane_store view)) = false) in Source.
   rewrite Source in Next. unfold recorded. rewrite Next CheckerWiring.fitted_twice. reflexivity.
 - change (is_zero (Store.acc 1835%num (lane_store view)) = true /\
   is_zero (Store.acc 1852%num (lane_store view)) = false) in Source.
   destruct Source as [NoRead Write]. rewrite NoRead Write in Next.
   unfold recorded. rewrite Next CheckerWiring.fitted_twice. reflexivity.
Qed.
Lemma keep {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) packet :
 H.quiet (lane_store view) -> recorded packet (lane_store view) ->
 recorded packet (C.next_registers (view_state view)).
Proof.
 move=> [Normal [NoRead NoWrite]] Saved.
 have [Next _] := MemoryDataAddressCapture.MemoryDataAddressCapture.Capture.actual_payload_capture view Normal.
 rewrite NoRead NoWrite in Next.
 unfold recorded in *. rewrite Next CheckerWiring.fitted_twice. exact Saved.
Qed.
Lemma carry {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) packet old :
 C.state_at [::] previous = Some old -> recorded packet (C.next_registers old) -> recorded packet (lane_store view).
Proof.
 move=> Root Saved.
 have Current := lane_current_carry view (B.reg B.Address) (B.width B.Address) (B.clock B.Address)
 (B.decl_prefix B.Address) (B.decl_suffix B.Address) old Root (B.decl_split B.Address)
 (B.decl_after B.Address) MemoryDataAddressCapture.MemoryDataAddressCapture.pending_frame.
 change (Store.acc 9%num (lane_store view) = Store.acc 9%num (C.next_registers old)) in Current.
 unfold recorded in *. by rewrite Current.
Qed.
Theorem origin choices read init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 forall phase previous sample states (view:edge_view choices phase previous sample states),
 ProtocolRun.execute choices start xs previous ->
 Store.acc (MemoryReportFlagStep.MemoryReportFlagStep.reg read) (lane_store view) = [::true] ->
 exists packet, MemoryReportRequestHistory.MemoryReportRequestHistory.requested choices read start xs packet /\
 recorded packet (lane_store view).
Proof.
 refine (MemoryReportRequestHistory.MemoryReportRequestHistory.origin choices read recorded _ _ _ init start xs).
 - move=> phase previous sample states view Source. exact (capture read view Source).
 - move=> packet phase previous sample states view Quiet Saved. exact (keep view packet Quiet Saved).
 - move=> packet phase previous sample states view old Root Saved. exact (carry view packet old Root Saved).
Qed.
Print Assumptions capture.
Print Assumptions keep.
Print Assumptions carry.
Print Assumptions origin.
End MemoryReportAddressHistory.
