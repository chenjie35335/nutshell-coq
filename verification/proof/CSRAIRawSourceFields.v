From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require DUTRVCBitwiseReadIndices CSRAIInstructionClassDecode CSRAICaptureFunctionFields CSRAISourceSelection DUTClassInputConditions DUTInstructionClassPriority DUTBitwiseDestinationControl DUTDecodedInstructionSources DUTRawSourceKinds DUTDestinationControlBindings DUTBitwiseDestinationPorts ImmediatePayloadNodeSemantics DecoderMaskDisjoint DUTRVCDecodedRegisters DUTBitwiseFunctionSelection CSRRegisterSourceKindDecode DUTClassMaskConditions DUTClassBitPatternTags SourceKindTableSemantics ParameterizedRFTransitionCone.
Module CSRAIRawSourceFields.









Lemma class_guards:map fst(take 76 DUTInstructionClassPriority.DUTInstructionClassPriority.rows0)=map DUTClassMaskConditions.DUTClassMaskConditions.condition_node(take 76(DUTClassMaskConditions.DUTClassMaskConditions.entries false)).
Proof. reflexivity. Qed.
Lemma class_split:DUTInstructionClassPriority.DUTInstructionClassPriority.rows0=take 76 DUTInstructionClassPriority.DUTInstructionClassPriority.rows0++(DUTClassMaskConditions.DUTClassMaskConditions.condition_node CSRAICaptureFunctionFields.CSRAICaptureFunctionFields.selected,4)::drop 77 DUTInstructionClassPriority.DUTInstructionClassPriority.rows0.
Proof. reflexivity. Qed.
Theorem actual_class {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 CSRAIInstructionClassDecode.CSRAIInstructionClassDecode.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->Store.acc 50658%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4 4.
Proof.
 move=>Pattern.
 have Selected:=DUTClassInputConditions.DUTClassInputConditions.actual_input_condition view false CSRAICaptureFunctionFields.CSRAICaptureFunctionFields.selected CSRAICaptureFunctionFields.CSRAICaptureFunctionFields.selected_member.
 have Match:DUTClassMaskConditions.DUTClassMaskConditions.matches CSRAICaptureFunctionFields.CSRAICaptureFunctionFields.selected(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.normalized_match CSRAICaptureFunctionFields.CSRAICaptureFunctionFields.chosen_mask CSRAICaptureFunctionFields.CSRAICaptureFunctionFields.chosen_literal. exact Pattern. }
 rewrite Match in Selected.
 have Earlier:List.Forall(fun e=>is_zero(Store.acc(DUTClassMaskConditions.DUTClassMaskConditions.condition_node e)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take 76(DUTClassMaskConditions.DUTClassMaskConditions.entries false)).
 { apply List.Forall_forall. move=>e Member.
   have EM:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.in_take _ _ _ _ Member.
   have /andP[/eqP Width Different]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRAICaptureFunctionFields.CSRAICaptureFunctionFields.prefix_certificate Member.
   have Value:=DUTClassInputConditions.DUTClassInputConditions.actual_input_condition view false e EM.
   case Other:(DUTClassMaskConditions.DUTClassMaskConditions.matches e(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last by rewrite Value Other.
   have OtherMatch:=Other. rewrite CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.normalized_match in OtherMatch.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.matching_cross 64(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))CSRAIInstructionClassDecode.CSRAIInstructionClassDecode.mask(CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.mask64 e)CSRAIInstructionClassDecode.CSRAIInstructionClassDecode.literal(CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.literal64 e)CSRAIInstructionClassDecode.CSRAIInstructionClassDecode.mask_size Width(elimT eqP Pattern)(elimT eqP OtherMatch).
   by rewrite Cross eqxx in Different. }
 have Prefix:List.Forall(fun r:VarOrder.T*nat=>is_zero(Store.acc r.1(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take 76 DUTInstructionClassPriority.DUTInstructionClassPriority.rows0).
 { apply List.Forall_forall. move=>r Member. have GM:=List.in_map fst _ _ Member.
   change(List.In r.1(map fst(take 76 DUTInstructionClassPriority.DUTInstructionClassPriority.rows0)))in GM. rewrite class_guards in GM.
   apply List.in_map_iff in GM as[e[Same EM]]. have Off:=proj1(List.Forall_forall _ _)Earlier e EM. by rewrite Same in Off. }
 have On:is_zero(Store.acc(DUTClassMaskConditions.DUTClassMaskConditions.condition_node CSRAICaptureFunctionFields.CSRAICaptureFunctionFields.selected)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Selected.
 rewrite(DUTInstructionClassPriority.DUTInstructionClassPriority.actual_decoded_class_0 view)class_split.
 by rewrite(DUTBitwiseDestinationControl.DUTBitwiseDestinationControl.first_class _ (DUTClassMaskConditions.DUTClassMaskConditions.condition_node CSRAICaptureFunctionFields.CSRAICaptureFunctionFields.selected,4) _ _ Prefix On).
Qed.
Theorem decoded_class {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 CSRAIInstructionClassDecode.CSRAIInstructionClassDecode.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->DUTClassBitPatternTags.DUTClassBitPatternTags.decode false(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 4.
Proof.
 move=>Pattern. have Decoded:=actual_class view Pattern.
 have Equation:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_decoded_class view false.
 change(Store.acc 50658%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(DUTClassBitPatternTags.DUTClassBitPatternTags.decode false(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Equation.
 rewrite Decoded in Equation. have Equal:=f_equal to_nat Equation.
 have Bound:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.decoded_class_bound(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 rewrite(@to_nat_from_nat_bounded 4 4 Logic.eq_refl)(@to_nat_from_nat_bounded 4 _ Bound)in Equal. exact(Logic.eq_sym Equal).
Qed.
Lemma decoded_left word:DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.decoded 6 word=DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index word 9 7.
Proof. reflexivity. Qed.
Theorem normal_class {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 CSRAIInstructionClassDecode.CSRAIInstructionClassDecode.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(ActualRegisterLane.ActualRegisterLane.lane_store view)= 4.
Proof. move=>Pattern Clear. rewrite /DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag /DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class /DUTClassBitPatternTags.DUTClassBitPatternTags.fault_id Clear(decoded_class view Pattern). reflexivity. Qed.
Theorem normal_source_kinds {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 CSRAIInstructionClassDecode.CSRAIInstructionClassDecode.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 3349%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 3348%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Pattern Clear. have Class:=normal_class view Pattern Clear.
 have[Left Right]:=DUTRawSourceKinds.DUTRawSourceKinds.actual_kinds view false.
 unfold DUTRawSourceKinds.DUTRawSourceKinds.kind1 in Left. unfold DUTRawSourceKinds.DUTRawSourceKinds.kind2 in Right.
 rewrite Class /SourceKindTableSemantics.SourceKindTableSemantics.pc_source /SourceKindTableSemantics.SourceKindTableSemantics.immediate_source in Left,Right.
 rewrite andbF in Left. exact(conj Left Right).
Qed.
Theorem normal_indices {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 CSRAIInstructionClassDecode.CSRAIInstructionClassDecode.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 3345%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))9 7 /\
 Store.acc 3344%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 5.
Proof.
 move=>Pattern Clear. have Class:=normal_class view Pattern Clear.
 have PC:SourceKindTableSemantics.SourceKindTableSemantics.pc_source(DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Class.
 have Imm:SourceKindTableSemantics.SourceKindTableSemantics.immediate_source(DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Class.
 have Compressed:=CSRAISourceSelection.CSRAISourceSelection.compressed view Pattern. have[Tag1 _]:=CSRAISourceSelection.CSRAISourceSelection.actual_tags view Pattern.
 have[Read1 Read2]:=DUTRawRegisterSource.DUTRawRegisterSource.actual_read_contract view false. have[Select1 Select2]:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.actual_selection view false.
 rewrite Select1 in Read1. rewrite Select2 in Read2. unfold DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected1 in Read1. unfold DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected2 in Read2.
 rewrite PC Compressed Tag1 decoded_left in Read1. rewrite Imm in Read2.
 split.
 - rewrite Read1. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. unfold DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index,DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.prime. by rewrite size_cat size_from_nat.
 - rewrite Read2. exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ (size_zeros 5)).
Qed.
Theorem actual_write_port {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 CSRAIInstructionClassDecode.CSRAIInstructionClassDecode.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->Store.acc 3343%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 move=>Pattern. have Class:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_class view false.
 unfold DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class in Class. rewrite(decoded_class view Pattern)in Class.
 change(Store.acc 49965%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(if is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then 4 else 0))in Class.
 have All:=DUTDestinationControlBindings.DUTDestinationControlBindings.actual_equations choices phase previous inputs states view false.
 have Node:=proj1(List.Forall_forall _ _)All _ (or_introl Logic.eq_refl).
 have[_ Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)49905%num 49965%num 2 2 Node.
 rewrite(proj1(DUTBitwiseDestinationPorts.DUTBitwiseDestinationPorts.actual_ports view))Value Class.
 case:(is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity.
Qed.
Print Assumptions actual_write_port.
End CSRAIRawSourceFields.
