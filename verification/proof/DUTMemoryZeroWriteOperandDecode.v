From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTMemoryFURowSemantics DUTBitwiseDestinationControl DUTBitwiseFunctionSelection DUTMemoryFunctionSelectedInput DUTRawSourceKinds ReferenceMemoryZeroWriteInstruction.
Module DUTMemoryZeroWriteOperandDecode.
Definition byte_row:=nth (DUTClassMaskConditions.DUTClassMaskConditions.Entry 0%num 0%num 0 [::] 0 [::]) DUTClassMaskConditions.DUTClassMaskConditions.entries0 34.
Lemma byte_member:List.In byte_row DUTClassMaskConditions.DUTClassMaskConditions.entries0.
Proof. do 34 right;left;reflexivity. Qed.
Lemma prefix_disjoint:all(fun r=>andB(DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.literal32 byte_row)(DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.mask32 r)!=andB(DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.literal32 r)(DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.mask32 byte_row))(take 34 DUTClassMaskConditions.DUTClassMaskConditions.entries0)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma prefix_guards:map fst(take 34 DUTInstructionClassPriority.DUTInstructionClassPriority.rows0)=map DUTClassMaskConditions.DUTClassMaskConditions.condition_node(take 34 DUTClassMaskConditions.DUTClassMaskConditions.entries0).
Proof. reflexivity. Qed.
Lemma class_split:DUTInstructionClassPriority.DUTInstructionClassPriority.rows0=take 34 DUTInstructionClassPriority.DUTInstructionClassPriority.rows0++(50731%num,2)::drop 35 DUTInstructionClassPriority.DUTInstructionClassPriority.rows0.
Proof. reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem byte_decoded_class:
 ReferenceMemoryZeroWriteInstruction.ReferenceMemoryZeroWriteInstruction.sb_pattern(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 50658%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4 2.
Proof.
 move=> Pattern.
 have Match:andB(low 32(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.mask32 byte_row)=DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.literal32 byte_row by exact Pattern.
 have Active:=DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.pattern_selected view byte_row byte_member Match.
 have Earlier:List.Forall(fun e=>is_zero(Store.acc(DUTClassMaskConditions.DUTClassMaskConditions.condition_node e)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take 34 DUTClassMaskConditions.DUTClassMaskConditions.entries0).
 { apply List.Forall_forall. move=> e EM.
   have Full:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.in_take _ _ _ _ EM.
   have Different:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ prefix_disjoint EM.
   have[_[_[_[_[Size _]]]]]:=proj1(List.Forall_forall _ _)DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.all_padded e Full.
   case Zero:(is_zero(Store.acc(DUTClassMaskConditions.DUTClassMaskConditions.condition_node e)(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
   have Other:=DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.selected_pattern view e Full Zero.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.mask32 byte_row)(DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.mask32 e)(size_low _ _)ltac:(reflexivity)Size.
   rewrite Match Other in Cross. rewrite Cross eqxx in Different. discriminate Different. }
 have Prefix:List.Forall(fun r:VarOrder.T*nat=>is_zero(Store.acc r.1(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take 34 DUTInstructionClassPriority.DUTInstructionClassPriority.rows0).
 { apply List.Forall_forall. move=> r RM. have M:=List.in_map fst _ _ RM.
   change(List.In r.1(map fst(take 34 DUTInstructionClassPriority.DUTInstructionClassPriority.rows0)))in M.
   rewrite prefix_guards in M. apply List.in_map_iff in M as[e[Same EM]].
   have Zero:=proj1(List.Forall_forall _ _)Earlier e EM. rewrite Same in Zero. exact Zero. }
 rewrite(DUTInstructionClassPriority.DUTInstructionClassPriority.actual_decoded_class_0 view)class_split.
 have On:is_zero(Store.acc 50731%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Active.
 rewrite(DUTBitwiseDestinationControl.DUTBitwiseDestinationControl.first_class _ (50731%num,2) _ _ Prefix On). reflexivity.
Qed.
Theorem lsu_input_no_fault:
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 1 ->
 is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=> FU.
 rewrite(DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function view false)(DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source view false)!ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low in FU.
 have[_[_ Actual]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view. rewrite Actual in FU.
 have[_ Same]:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.fault_copies view.
 unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_49909 in FU.
 rewrite Same in FU. case Fault:(is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in FU;first exact Fault. discriminate FU.
Qed.
Theorem byte_register_source:
 ReferenceMemoryZeroWriteInstruction.ReferenceMemoryZeroWriteInstruction.sb_pattern(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 1 ->
 Store.acc 3348%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Pattern FU. have Clear:=lsu_input_no_fault FU. have Decoded:=byte_decoded_class Pattern.
 have Equation:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_decoded_class view false.
 change(Store.acc 50658%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(DUTClassBitPatternTags.DUTClassBitPatternTags.decode false(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Equation.
 rewrite Decoded in Equation.
 have Bound:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.decoded_class_bound(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 have Tags:=f_equal to_nat Equation. rewrite (@to_nat_from_nat_bounded 4 _ Bound)in Tags.
 have Decode:DUTClassBitPatternTags.DUTClassBitPatternTags.decode false(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by symmetry;exact Tags.
 have[_ Kind]:=DUTRawSourceKinds.DUTRawSourceKinds.actual_kinds view false.
 unfold DUTRawSourceKinds.DUTRawSourceKinds.kind2,DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag,DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class in Kind.
 rewrite Clear Decode in Kind. exact Kind.
Qed.
End Actual.
Print Assumptions byte_register_source.
End DUTMemoryZeroWriteOperandDecode.
