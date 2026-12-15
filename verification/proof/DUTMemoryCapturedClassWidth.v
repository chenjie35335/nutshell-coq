From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTMemoryFunctionClassWidth DUTMemoryCapturedFunctionWidth.
Module DUTMemoryCapturedClassWidth.





Theorem idle_captured_class_width {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) write descriptor :
 List.In descriptor NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors ->
 Store.acc 44938%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;false] ->
 Store.acc 7966%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.function_tag descriptor) ->
 NutProof.DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width write (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selected_width descriptor).
Proof.
 intros Member Idle Function.
 have [a [b [Packed Width]]]:=DUTMemoryCapturedFunctionWidth.DUTMemoryCapturedFunctionWidth.idle_capture_function_width view write Idle.
 rewrite Function in Packed.
 have Class:=DUTMemoryFunctionClassWidth.DUTMemoryFunctionClassWidth.selected_function_width descriptor a b Member Packed.
 by rewrite Width Class.
Qed.
Print Assumptions idle_captured_class_width.
End DUTMemoryCapturedClassWidth.
