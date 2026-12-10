From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require CAddiwInstructionClassDecode CAddiwCaptureFunctionFields CAddiwSourceSelection DUTClassInputConditions DUTInstructionClassPriority DUTBitwiseDestinationControl DUTDecodedInstructionSources DUTRawSourceKinds DUTDestinationControlBindings DUTBitwiseDestinationPorts ImmediatePayloadNodeSemantics DecoderMaskDisjoint DUTRVCDecodedRegisters DUTBitwiseFunctionSelection CSRRegisterSourceKindDecode DUTClassMaskConditions DUTClassBitPatternTags SourceKindTableSemantics ParameterizedRFTransitionCone.
Module CAddiwRawSourceFields.
Module D:=CAddiwInstructionClassDecode.CAddiwInstructionClassDecode.
Module F:=CAddiwCaptureFunctionFields.CAddiwCaptureFunctionFields.
Module E:=DUTClassMaskConditions.DUTClassMaskConditions.
Module G:=CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module C:=DUTClassBitPatternTags.DUTClassBitPatternTags.
Module S:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.
Module R:=DUTRawRegisterSource.DUTRawRegisterSource.
Lemma class_guards:map fst(take 71 DUTInstructionClassPriority.DUTInstructionClassPriority.rows0)=map E.condition_node(take 71(E.entries false)).
Proof. reflexivity. Qed.
Lemma class_split:DUTInstructionClassPriority.DUTInstructionClassPriority.rows0=take 71 DUTInstructionClassPriority.DUTInstructionClassPriority.rows0++(E.condition_node F.selected,4)::drop 72 DUTInstructionClassPriority.DUTInstructionClassPriority.rows0.
Proof. reflexivity. Qed.
Theorem actual_class {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 D.pattern(Store.acc 3388%num(L.lane_store view)) ->Store.acc 50658%num(L.lane_store view)=from_nat 4 4.
Proof.
 move=>Pattern.
 have Selected:=DUTClassInputConditions.DUTClassInputConditions.actual_input_condition view false F.selected F.selected_member.
 have Match:E.matches F.selected(Store.acc 3388%num(L.lane_store view))=true.
 { rewrite G.normalized_match F.chosen_mask F.chosen_literal. exact Pattern. }
 rewrite Match in Selected.
 have Earlier:List.Forall(fun e=>is_zero(Store.acc(E.condition_node e)(L.lane_store view))=true)(take 71(E.entries false)).
 { apply List.Forall_forall. move=>e Member.
   have EM:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.in_take _ _ _ _ Member.
   have /andP[/eqP Width Different]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ F.prefix_certificate Member.
   have Value:=DUTClassInputConditions.DUTClassInputConditions.actual_input_condition view false e EM.
   case Other:(E.matches e(Store.acc 3388%num(L.lane_store view)));last by rewrite Value Other.
   have OtherMatch:=Other. rewrite G.normalized_match in OtherMatch.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.matching_cross 64(Store.acc 3388%num(L.lane_store view))D.mask(G.mask64 e)D.literal(G.literal64 e)D.mask_size Width(elimT eqP Pattern)(elimT eqP OtherMatch).
   by rewrite Cross eqxx in Different. }
 have Prefix:List.Forall(fun r:VarOrder.T*nat=>is_zero(Store.acc r.1(L.lane_store view))=true)(take 71 DUTInstructionClassPriority.DUTInstructionClassPriority.rows0).
 { apply List.Forall_forall. move=>r Member. have GM:=List.in_map fst _ _ Member.
   change(List.In r.1(map fst(take 71 DUTInstructionClassPriority.DUTInstructionClassPriority.rows0)))in GM. rewrite class_guards in GM.
   apply List.in_map_iff in GM as[e[Same EM]]. have Off:=proj1(List.Forall_forall _ _)Earlier e EM. by rewrite Same in Off. }
 have On:is_zero(Store.acc(E.condition_node F.selected)(L.lane_store view))=false by rewrite Selected.
 rewrite(DUTInstructionClassPriority.DUTInstructionClassPriority.actual_decoded_class_0 view)class_split.
 by rewrite(DUTBitwiseDestinationControl.DUTBitwiseDestinationControl.first_class _ (E.condition_node F.selected,4) _ _ Prefix On).
Qed.
Theorem decoded_class {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 D.pattern(Store.acc 3388%num(L.lane_store view)) ->C.decode false(Store.acc 3388%num(L.lane_store view))=4.
Proof.
 move=>Pattern. have Decoded:=actual_class view Pattern.
 have Equation:=C.actual_decoded_class view false.
 change(Store.acc 50658%num(L.lane_store view)=from_nat 4(C.decode false(Store.acc 3388%num(L.lane_store view))))in Equation.
 rewrite Decoded in Equation. have Equal:=f_equal to_nat Equation.
 have Bound:=S.decoded_class_bound(Store.acc 3388%num(L.lane_store view)).
 rewrite(@to_nat_from_nat_bounded 4 4 Logic.eq_refl)(@to_nat_from_nat_bounded 4 _ Bound)in Equal. exact(Logic.eq_sym Equal).
Qed.
Lemma decoded_left word:DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.decoded 2 word=extract 11 7 word.
Proof. change(LoCircuit.LoCircuit.fit(Fuint 5)(extract 11 7 word)=extract 11 7 word). exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ (size_extract 11 7 word)). Qed.
Theorem normal_class {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 D.pattern(Store.acc 3388%num(L.lane_store view)) ->is_zero(Store.acc 50659%num(L.lane_store view))=true ->S.class_tag false(L.lane_store view)=4.
Proof. move=>Pattern Clear. rewrite /S.class_tag /C.effective_class /C.fault_id Clear(decoded_class view Pattern). reflexivity. Qed.
Theorem normal_source_kinds {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 D.pattern(Store.acc 3388%num(L.lane_store view)) ->is_zero(Store.acc 50659%num(L.lane_store view))=true ->
 Store.acc 3349%num(L.lane_store view)=[::false] /\Store.acc 3348%num(L.lane_store view)=[::true].
Proof.
 move=>Pattern Clear. have Class:=normal_class view Pattern Clear.
 have[Left Right]:=DUTRawSourceKinds.DUTRawSourceKinds.actual_kinds view false.
 unfold DUTRawSourceKinds.DUTRawSourceKinds.kind1 in Left. unfold DUTRawSourceKinds.DUTRawSourceKinds.kind2 in Right.
 rewrite Class /SourceKindTableSemantics.SourceKindTableSemantics.pc_source /SourceKindTableSemantics.SourceKindTableSemantics.immediate_source in Left,Right.
 rewrite andbF in Left. exact(conj Left Right).
Qed.
Theorem normal_indices {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 D.pattern(Store.acc 3388%num(L.lane_store view)) ->is_zero(Store.acc 50659%num(L.lane_store view))=true ->
 Store.acc 3345%num(L.lane_store view)=extract 11 7(R.instruction_word false(L.lane_store view)) /\
 Store.acc 3344%num(L.lane_store view)=zeros 5.
Proof.
 move=>Pattern Clear. have Class:=normal_class view Pattern Clear.
 have PC:SourceKindTableSemantics.SourceKindTableSemantics.pc_source(S.class_tag false(L.lane_store view))=false by rewrite Class.
 have Imm:SourceKindTableSemantics.SourceKindTableSemantics.immediate_source(S.class_tag false(L.lane_store view))=true by rewrite Class.
 have Compressed:=CAddiwSourceSelection.CAddiwSourceSelection.compressed view Pattern. have[Tag1 _]:=CAddiwSourceSelection.CAddiwSourceSelection.actual_tags view Pattern.
 have[Read1 Read2]:=R.actual_read_contract view false. have[Select1 Select2]:=S.actual_selection view false.
 rewrite Select1 in Read1. rewrite Select2 in Read2. unfold S.selected1 in Read1. unfold S.selected2 in Read2.
 rewrite PC Compressed Tag1 decoded_left in Read1. rewrite Imm in Read2.
 split.
 - rewrite Read1. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. apply size_extract.
 - rewrite Read2. exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ (size_zeros 5)).
Qed.
Theorem actual_write_port {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 D.pattern(Store.acc 3388%num(L.lane_store view)) ->Store.acc 3343%num(L.lane_store view)=[::is_zero(Store.acc 50659%num(L.lane_store view))].
Proof.
 move=>Pattern. have Class:=C.actual_class view false.
 unfold C.effective_class in Class. rewrite(decoded_class view Pattern)in Class.
 change(Store.acc 49965%num(L.lane_store view)=from_nat 4(if is_zero(Store.acc 50659%num(L.lane_store view))then 4 else 0))in Class.
 have All:=DUTDestinationControlBindings.DUTDestinationControlBindings.actual_equations choices phase previous inputs states view false.
 have Node:=proj1(List.Forall_forall _ _)All _ (or_introl Logic.eq_refl).
 have[_ Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::](V.view_types view)(L.lane_store view)49905%num 49965%num 2 2 Node.
 rewrite(proj1(DUTBitwiseDestinationPorts.DUTBitwiseDestinationPorts.actual_ports view))Value Class.
 case:(is_zero(Store.acc 50659%num(L.lane_store view)));reflexivity.
Qed.
Print Assumptions normal_indices.
Print Assumptions actual_write_port.
End CAddiwRawSourceFields.
