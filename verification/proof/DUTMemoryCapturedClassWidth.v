From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTMemoryFunctionClassWidth DUTMemoryCapturedFunctionWidth.
Module DUTMemoryCapturedClassWidth.
Module D:=DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.
Module R:=ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module O:=DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.
Theorem idle_captured_class_width {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) write descriptor :
 List.In descriptor D.selectors ->
 Store.acc 44938%num(L.lane_store view)=[::false;false;false] ->
 Store.acc 7966%num(L.lane_store view)=from_nat 7(D.function_tag descriptor) ->
 O.captured_width write (L.lane_store view)=from_nat 7(R.selected_width descriptor).
Proof.
 intros Member Idle Function.
 have [a [b [Packed Width]]]:=DUTMemoryCapturedFunctionWidth.DUTMemoryCapturedFunctionWidth.idle_capture_function_width view write Idle.
 rewrite Function in Packed.
 have Class:=DUTMemoryFunctionClassWidth.DUTMemoryFunctionClassWidth.selected_function_width descriptor a b Member Packed.
 by rewrite Width Class.
Qed.
Print Assumptions idle_captured_class_width.
End DUTMemoryCapturedClassWidth.
