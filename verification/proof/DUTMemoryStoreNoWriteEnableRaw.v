From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require DUTMemoryZeroStoreOperandDecode DUTDestinationControlBindings DUTBitwiseDestinationPorts ImmediatePayloadNodeSemantics.
Module DUTMemoryStoreNoWriteEnableRaw.
Theorem raw_store_no_write {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 3343%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>[code[Bound Pattern]].
 have Decoded:=DUTMemoryZeroStoreOperandDecode.DUTMemoryZeroStoreOperandDecode.store_decoded_class view code Bound Pattern.
 have Equation:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_decoded_class view false.
 change(Store.acc 50658%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(DUTClassBitPatternTags.DUTClassBitPatternTags.decode false(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Equation.
 rewrite Decoded in Equation.
 have ClassBound:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.decoded_class_bound(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 have Tags:=f_equal to_nat Equation. rewrite(@to_nat_from_nat_bounded 4 _ ClassBound)in Tags.
 have Decode:DUTClassBitPatternTags.DUTClassBitPatternTags.decode false(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by symmetry;exact Tags.
 have Class:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_class view false.
 change(Store.acc 49965%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class false(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Class.
 unfold DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class in Class. rewrite Decode in Class.
 have Equations:=DUTDestinationControlBindings.DUTDestinationControlBindings.actual_equations choices phase previous inputs states view false.
 have Node:=proj1(List.Forall_forall _ _)Equations(@Snode VarOrder.T 49905%num(@Eprim_unop VarOrder.T(Uextr 2 2)(@Eref VarOrder.T 49965%num)))ltac:(left;reflexivity).
 have[_ Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)49905%num 49965%num 2 2 Node.
 have Disabled:Store.acc 49905%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { rewrite Value Class. destruct(is_zero(Store.acc(DUTClassBitPatternTags.DUTClassBitPatternTags.fault_id false)(ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity. }
 rewrite(proj1(DUTBitwiseDestinationPorts.DUTBitwiseDestinationPorts.actual_ports view))Disabled. reflexivity.
Qed.
Print Assumptions raw_store_no_write.
End DUTMemoryStoreNoWriteEnableRaw.
