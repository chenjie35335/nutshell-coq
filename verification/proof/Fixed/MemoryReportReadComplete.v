From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution
 MemoryReportFlagBits MemoryReportFlagCone MemoryReportFlagStep MemoryReportReadAdvance.
Module MemoryReportReadComplete.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module O := MemoryReportFlagCone.MemoryReportFlagCone.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Theorem completed choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 13%num (lane_store view) = [::true] ->
 is_zero (Store.acc 1808%num (lane_store view)) = false ->
 Store.acc 13%num (C.next_registers (view_state view)) = [::false].
Proof.
 move=> Init Trace Saved Completed.
 have [r [w [rr [wr [response Front]]]]] := MemoryReportFlagBits.MemoryReportFlagBits.frontier
 choices init start xs Init phase previous sample states view Trace.
 have Read := MemoryReportReadAdvance.MemoryReportReadAdvance.field_value _ _ _
 13%num (Fuint 1) [::r] Front ltac:(unfold O.frontier; by left).
 have Resp := MemoryReportReadAdvance.MemoryReportReadAdvance.field_value _ _ _
 1808%num (Fuint 1) [::response] Front ltac:(unfold O.frontier; do 4 right; left; reflexivity).
 have Eq := Logic.eq_trans (Logic.eq_sym Read) Saved. injection Eq as RTrue. subst r.
 rewrite Resp in Completed. destruct response; last discriminate.
 have Next := MemoryReportFlagStep.MemoryReportFlagStep.next_value view true true w rr wr true Front.
 change (Store.acc 13%num (C.next_registers (view_state view)) =
 [::if is_zero (Store.acc 2%num (lane_store view)) then false else false]) in Next.
 case Reset:(is_zero (Store.acc 2%num (lane_store view))) in Next; exact Next.
Qed.
Print Assumptions completed.
End MemoryReportReadComplete.
