From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution
 MemoryReportFlagBits MemoryReportFlagCone MemoryReportFlagStep MemoryReportReadAdvance.
Module MemoryReportReadCapture.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module O := MemoryReportFlagCone.MemoryReportFlagCone.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Theorem first_request choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 is_zero (Store.acc 2%num (lane_store view)) = true ->
 Store.acc 13%num (lane_store view) = [::false] ->
 is_zero (Store.acc 1835%num (lane_store view)) = false ->
 Store.acc 13%num (C.next_registers (view_state view)) = [::true].
Proof.
 move=> Init Trace Normal Clear Issue.
 have [r [w [rr [wr [response Front]]]]] := MemoryReportFlagBits.MemoryReportFlagBits.frontier
 choices init start xs Init phase previous sample states view Trace.
 have Read := MemoryReportReadAdvance.MemoryReportReadAdvance.field_value _ _ _
 13%num (Fuint 1) [::r] Front ltac:(unfold O.frontier; by left).
 have Req := MemoryReportReadAdvance.MemoryReportReadAdvance.field_value _ _ _
 1835%num (Fuint 1) [::rr] Front ltac:(unfold O.frontier; do 2 right; left; reflexivity).
 have Eq := Logic.eq_trans (Logic.eq_sym Read) Clear. injection Eq as RFalse. subst r.
 rewrite Req in Issue. destruct rr; last discriminate.
 have Next := MemoryReportFlagStep.MemoryReportFlagStep.next_value view true false w true wr response Front.
 change (Store.acc 13%num (C.next_registers (view_state view)) =
 [::if is_zero (Store.acc 2%num (lane_store view)) then O.next_read false w true wr response else false]) in Next.
 have Captured : O.next_read false w true wr response = true by destruct response.
 rewrite Normal Captured in Next. exact Next.
Qed.
Print Assumptions first_request.
End MemoryReportReadCapture.
