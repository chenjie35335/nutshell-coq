From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTMemoryFURowSemantics DUTBitwiseDestinationControl DUTBitwiseFunctionSelection DUTMemoryFunctionSelectedInput DUTRawSourceKinds MemoryZeroStoreInstruction DUTMemoryZeroWriteOperandDecode.
Module DUTMemoryZeroStoreOperandDecode.
Definition selected_index size:=match size with 0=>34|1=>35|2=>36|_=>48 end.
Definition selected_row size:=nth (DUTClassMaskConditions.DUTClassMaskConditions.Entry 0%num 0%num 0 [::] 0 [::]) DUTClassMaskConditions.DUTClassMaskConditions.entries0(selected_index size).
Lemma selected_member size:size<4 ->List.In(selected_row size)DUTClassMaskConditions.DUTClassMaskConditions.entries0.
Proof. destruct size as[|[|[|[|size]]]];move=>Bound;try discriminate Bound.
 - do 34 right;left;reflexivity.
 - do 35 right;left;reflexivity.
 - do 36 right;left;reflexivity.
 - do 48 right;left;reflexivity.
Qed.
Lemma selected_mask size:size<4 ->DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.mask32(selected_row size)=MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_mask.
Proof. destruct size as[|[|[|[|size]]]];move=>Bound;try discriminate Bound;reflexivity. Qed.
Lemma selected_literal size:size<4 ->DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.literal32(selected_row size)=MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_literal size.
Proof. destruct size as[|[|[|[|size]]]];move=>Bound;try discriminate Bound;reflexivity. Qed.
Lemma prefix_disjoint size:size<4 ->all(fun r=>andB(DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.literal32(selected_row size))(DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.mask32 r)!=andB(DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.literal32 r)(DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.mask32(selected_row size)))(take(selected_index size)DUTClassMaskConditions.DUTClassMaskConditions.entries0)=true.
Proof. destruct size as[|[|[|[|size]]]];move=>Bound;try discriminate Bound;vm_compute;reflexivity. Qed.
Lemma prefix_guards size:size<4 ->map fst(take(selected_index size)DUTInstructionClassPriority.DUTInstructionClassPriority.rows0)=map DUTClassMaskConditions.DUTClassMaskConditions.condition_node(take(selected_index size)DUTClassMaskConditions.DUTClassMaskConditions.entries0).
Proof. destruct size as[|[|[|[|size]]]];move=>Bound;try discriminate Bound;reflexivity. Qed.
Lemma class_split size:size<4 ->DUTInstructionClassPriority.DUTInstructionClassPriority.rows0=take(selected_index size)DUTInstructionClassPriority.DUTInstructionClassPriority.rows0++(DUTClassMaskConditions.DUTClassMaskConditions.condition_node(selected_row size),2)::drop(selected_index size).+1 DUTInstructionClassPriority.DUTInstructionClassPriority.rows0.
Proof. destruct size as[|[|[|[|size]]]];move=>Bound;try discriminate Bound;reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem store_decoded_class size:size<4 ->
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern size(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 50658%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4 2.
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
 rewrite(DUTBitwiseDestinationControl.DUTBitwiseDestinationControl.first_class _ (DUTClassMaskConditions.DUTClassMaskConditions.condition_node(selected_row size),2) _ _ Prefix On). reflexivity.
Qed.
Theorem store_register_source size:size<4 ->
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern size(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 1 ->
 Store.acc 3348%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Bound Pattern FU. have Clear:=DUTMemoryZeroWriteOperandDecode.DUTMemoryZeroWriteOperandDecode.lsu_input_no_fault view FU. have Decoded:=store_decoded_class size Bound Pattern.
 have Equation:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_decoded_class view false.
 change(Store.acc 50658%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(DUTClassBitPatternTags.DUTClassBitPatternTags.decode false(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Equation.
 rewrite Decoded in Equation.
 have ClassBound:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.decoded_class_bound(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 have Tags:=f_equal to_nat Equation. rewrite (@to_nat_from_nat_bounded 4 _ ClassBound)in Tags.
 have Decode:DUTClassBitPatternTags.DUTClassBitPatternTags.decode false(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by symmetry;exact Tags.
 have[_ Kind]:=DUTRawSourceKinds.DUTRawSourceKinds.actual_kinds view false.
 unfold DUTRawSourceKinds.DUTRawSourceKinds.kind2,DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag,DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class in Kind.
 rewrite Clear Decode in Kind. exact Kind.
Qed.
End Actual.
Print Assumptions store_register_source.
End DUTMemoryZeroStoreOperandDecode.
