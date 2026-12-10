From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTMemoryFURowSemantics DUTBitwiseDestinationControl DUTBitwiseFunctionSelection DUTMemoryFunctionSelectedInput DUTRawSourceKinds BranchInstruction DUTMemoryZeroWriteOperandDecode.
Module DUTBranchOperandDecode.
Definition selected_index size:=23+size.
Definition selected_row size:=nth (DUTClassMaskConditions.DUTClassMaskConditions.Entry 0%num 0%num 0 [::] 0 [::]) DUTClassMaskConditions.DUTClassMaskConditions.entries0(selected_index size).
Lemma selected_member size:size<6 ->List.In(selected_row size)DUTClassMaskConditions.DUTClassMaskConditions.entries0.
Proof. destruct size as[|[|[|[|[|[|size]]]]]];move=>Bound;try discriminate Bound.
 - do 23 right;left;reflexivity.
 - do 24 right;left;reflexivity.
 - do 25 right;left;reflexivity.
 - do 26 right;left;reflexivity.
 - do 27 right;left;reflexivity.
 - do 28 right;left;reflexivity.
Qed.
Lemma selected_mask size:size<6 ->DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.mask32(selected_row size)=BranchInstruction.BranchInstruction.branch_mask.
Proof. destruct size as[|[|[|[|[|[|size]]]]]];move=>Bound;try discriminate Bound;reflexivity. Qed.
Lemma selected_literal size:size<6 ->DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.literal32(selected_row size)=BranchInstruction.BranchInstruction.branch_literal size.
Proof. destruct size as[|[|[|[|[|[|size]]]]]];move=>Bound;try discriminate Bound;reflexivity. Qed.
Lemma prefix_disjoint size:size<6 ->all(fun r=>andB(DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.literal32(selected_row size))(DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.mask32 r)!=andB(DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.literal32 r)(DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.mask32(selected_row size)))(take(selected_index size)DUTClassMaskConditions.DUTClassMaskConditions.entries0)=true.
Proof. destruct size as[|[|[|[|[|[|size]]]]]];move=>Bound;try discriminate Bound;vm_compute;reflexivity. Qed.
Lemma prefix_guards size:size<6 ->map fst(take(selected_index size)DUTInstructionClassPriority.DUTInstructionClassPriority.rows0)=map DUTClassMaskConditions.DUTClassMaskConditions.condition_node(take(selected_index size)DUTClassMaskConditions.DUTClassMaskConditions.entries0).
Proof. destruct size as[|[|[|[|[|[|size]]]]]];move=>Bound;try discriminate Bound;reflexivity. Qed.
Lemma class_split size:size<6 ->DUTInstructionClassPriority.DUTInstructionClassPriority.rows0=take(selected_index size)DUTInstructionClassPriority.DUTInstructionClassPriority.rows0++(DUTClassMaskConditions.DUTClassMaskConditions.condition_node(selected_row size),1)::drop(selected_index size).+1 DUTInstructionClassPriority.DUTInstructionClassPriority.rows0.
Proof. destruct size as[|[|[|[|[|[|size]]]]]];move=>Bound;try discriminate Bound;reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem branch_decoded_class size:size<6 ->
 BranchInstruction.BranchInstruction.branch_pattern size(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 50658%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4 1.
Proof.
 move=> Bound Pattern.
 have Match:andB(low 32(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.mask32 (selected_row size))=DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.literal32 (selected_row size) by rewrite(selected_mask size Bound)(selected_literal size Bound);exact Pattern.
 have Active:=DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.pattern_selected view (selected_row size) (selected_member size Bound) Match.
 have Earlier:List.Forall(fun e=>is_zero(Store.acc(DUTClassMaskConditions.DUTClassMaskConditions.condition_node e)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take(selected_index size) DUTClassMaskConditions.DUTClassMaskConditions.entries0).
 { apply List.Forall_forall. move=> e EM.
   have Full:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.in_take _ _ _ _ EM.
   have Different:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (prefix_disjoint size Bound) EM.
   have[_[_[_[_[Size _]]]]]:=proj1(List.Forall_forall _ _)DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.all_padded e Full.
   case Zero:(is_zero(Store.acc(DUTClassMaskConditions.DUTClassMaskConditions.condition_node e)(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
   have Other:=DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.selected_pattern view e Full Zero.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.mask32 (selected_row size))(DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.mask32 e)(size_low _ _)ltac:(rewrite(selected_mask size Bound);reflexivity)Size.
   rewrite Match Other in Cross. rewrite Cross eqxx in Different. discriminate Different. }
 have Prefix:List.Forall(fun r:VarOrder.T*nat=>is_zero(Store.acc r.1(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take(selected_index size) DUTInstructionClassPriority.DUTInstructionClassPriority.rows0).
 { apply List.Forall_forall. move=> r RM. have M:=List.in_map fst _ _ RM.
   change(List.In r.1(map fst(take(selected_index size) DUTInstructionClassPriority.DUTInstructionClassPriority.rows0)))in M.
   rewrite (prefix_guards size Bound) in M. apply List.in_map_iff in M as[e[Same EM]].
   have Zero:=proj1(List.Forall_forall _ _)Earlier e EM. rewrite Same in Zero. exact Zero. }
 rewrite(DUTInstructionClassPriority.DUTInstructionClassPriority.actual_decoded_class_0 view)(class_split size Bound).
 have On:is_zero(Store.acc(DUTClassMaskConditions.DUTClassMaskConditions.condition_node(selected_row size))(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Active.
 rewrite(DUTBitwiseDestinationControl.DUTBitwiseDestinationControl.first_class _ (DUTClassMaskConditions.DUTClassMaskConditions.condition_node(selected_row size),1) _ _ Prefix On). reflexivity.
Qed.
End Actual.
End DUTBranchOperandDecode.
