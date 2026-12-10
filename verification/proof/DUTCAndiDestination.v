From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTRVCBitwiseClass DUTDestinationControlBindings.
From NutProof Require DUTRVCDestinationLookup DUTBitwiseDestinationTypes DUTBitwiseDestinationPorts DUTRawRegisterIndexSemantics.
From NutProof Require Import ReferenceAddPathTypeMembers.
From NutProof Require DUTCAndiControl.
Module DUTCAndiDestination.
Import DUTRVCDestinationLookup.DUTRVCDestinationLookup.
Definition rvc_row (_:unit) := 13.
Lemma pattern_metadata f : DUTCAndiControl.DUTCAndiControl.supported f=true ->
 rvc_row f<33 /\
 RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern(rvc_row f))=zext 32(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.mask32(DUTCAndiControl.DUTCAndiControl.selected f)) /\
 RVCInstructionPatterns.RVCInstructionPatterns.literal(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern(rvc_row f))=zext 32(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.literal32(DUTCAndiControl.DUTCAndiControl.selected f)) /\
 (forall word,RVCInstructionPatterns.RVCInstructionPatterns.exclusion(rvc_row f)word=true) /\
 RVCInstructionPatterns.RVCInstructionPatterns.tag false(rvc_row f)=6 /\
 RVCInstructionPatterns.RVCInstructionPatterns.tag true(rvc_row f)=0.
Proof. destruct f;vm_compute;intro Supported;try discriminate Supported;repeat split;reflexivity. Qed.
Lemma source_pattern_guard {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)f :
 DUTCAndiControl.DUTCAndiControl.supported f=true ->
 DUTRVCBitwiseFunctionSelection.DUTRVCBitwiseFunctionSelection.pattern(DUTCAndiControl.DUTCAndiControl.selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 RVCInstructionPatterns.RVCInstructionPatterns.class_guard(rvc_row f)(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Supported Pattern.
 have [Bound[Mask[Literal[Exclusion Tags]]]]:=pattern_metadata f Supported.
 have[Size _]:=proj1(List.Forall_forall _ _)DUTRVCBitwiseFunctionSelection.DUTRVCBitwiseFunctionSelection.padded_rows _ (DUTCAndiControl.DUTCAndiControl.selected_member f Supported).
 unfold RVCInstructionPatterns.RVCInstructionPatterns.class_guard,RVCInstructionPatterns.RVCInstructionPatterns.matches.
 rewrite Exclusion andbT Mask Literal. apply/eqP; symmetry.
 rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB.
 have Keep:low 64(zext 32(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.mask32(DUTCAndiControl.DUTCAndiControl.selected f)))=zext 32(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.mask32(DUTCAndiControl.DUTCAndiControl.selected f)).
 { apply DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size. by rewrite size_zext Size. }
 rewrite Keep (DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.andB_narrow 32 32 _ _ Size).
 rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ (erefl true:32<=64)).
 by rewrite Pattern.
Qed.
Lemma split_rows : DUTRVCDestinationTag.DUTRVCDestinationTag.rows=
 take 13 DUTRVCDestinationTag.DUTRVCDestinationTag.rows++(DUTRVCDestinationTag.DUTRVCDestinationTag.condition 13,6)::drop 14 DUTRVCDestinationTag.DUTRVCDestinationTag.rows.
Proof. reflexivity. Qed.
Theorem selected_tag {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)f :
 DUTCAndiControl.DUTCAndiControl.supported f=true ->
 DUTRVCBitwiseFunctionSelection.DUTRVCBitwiseFunctionSelection.pattern(DUTCAndiControl.DUTCAndiControl.selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 50303%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4 6.
Proof.
 intros Supported Pattern. have Guard:=source_pattern_guard view f Supported Pattern.
 change(RVCInstructionPatterns.RVCInstructionPatterns.class_guard 13(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)in Guard.
 have Conditions:forall i,i<13 ->is_zero(Store.acc(DUTRVCDestinationTag.DUTRVCDestinationTag.condition i)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { intros i Earlier. have No:=RVCInstructionPatterns.RVCInstructionPatterns.earlier_false 13 i _ (erefl true)Earlier Guard.
 rewrite(DUTRVCDestinationTag.DUTRVCDestinationTag.actual_condition view i(ltn_trans Earlier(erefl true:13<33)))(negbTE No). reflexivity. }
 have Prefix:List.Forall(fun row:VarOrder.T*nat=>is_zero(Store.acc row.1(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take 13 DUTRVCDestinationTag.DUTRVCDestinationTag.rows).
 {
 apply List.Forall_cons;[exact(Conditions 0(erefl true))|].
 apply List.Forall_cons;[exact(Conditions 1(erefl true))|].
 apply List.Forall_cons;[exact(Conditions 2(erefl true))|].
 apply List.Forall_cons;[exact(Conditions 3(erefl true))|].
 apply List.Forall_cons;[exact(Conditions 4(erefl true))|].
 apply List.Forall_cons;[exact(Conditions 5(erefl true))|].
 apply List.Forall_cons;[exact(Conditions 6(erefl true))|].
 apply List.Forall_cons;[exact(Conditions 7(erefl true))|].
 apply List.Forall_cons;[exact(Conditions 8(erefl true))|].
 apply List.Forall_cons;[exact(Conditions 9(erefl true))|].
 apply List.Forall_cons;[exact(Conditions 10(erefl true))|].
 apply List.Forall_cons;[exact(Conditions 11(erefl true))|].
 apply List.Forall_cons;[exact(Conditions 12(erefl true))|].
 constructor. }
 have Active:is_zero(Store.acc(DUTRVCDestinationTag.DUTRVCDestinationTag.condition 13)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { move/andP:Guard=>[Match _]. rewrite(DUTRVCDestinationTag.DUTRVCDestinationTag.actual_condition view 13(erefl true))Match. reflexivity. }
 rewrite(proj2(DUTRVCDestinationTag.DUTRVCDestinationTag.actual_priority view)).
 change(from_nat 4(DUTInstructionClassPriority.DUTInstructionClassPriority.priority DUTRVCDestinationTag.DUTRVCDestinationTag.rows(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4 6).
 rewrite split_rows(DUTBitwiseDestinationControl.DUTBitwiseDestinationControl.first_class _ (DUTRVCDestinationTag.DUTRVCDestinationTag.condition 13,6) _ _ Prefix Active). reflexivity.
Qed.
Theorem actual_lookup {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)f :
 DUTCAndiControl.DUTCAndiControl.supported f=true ->
 DUTRVCBitwiseFunctionSelection.DUTRVCBitwiseFunctionSelection.pattern(DUTCAndiControl.DUTCAndiControl.selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 50263%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))9 7.
Proof.
 intros Supported Pattern.
 have TagType:=proj1(DUTRVCDestinationTag.DUTRVCDestinationTag.actual_priority view).
 have Tag:=selected_tag view f Supported Pattern.
 have[T0 W0]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view 0 0(erefl true)(erefl true).
 have[T1 W1]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view 0 1(erefl true)(erefl true).
 have[T2 W2]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view 0 2(erefl true)(erefl true).
 have[T3 W3]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view 0 3(erefl true)(erefl true).
 have[T4 W4]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view 0 4(erefl true)(erefl true).
 have[T5 W5]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view 0 5(erefl true)(erefl true).
 have[T6 W6]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view 0 6(erefl true)(erefl true).
 have Frontier:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 0) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 1) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 2) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 3) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 4) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 5) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 6)).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,frontier.
 apply List.Forall_cons;[exact(conj TagType Tag)|].
 apply List.Forall_cons;[split;[exact T0|reflexivity]|].
 apply List.Forall_cons;[split;[exact T1|reflexivity]|].
 apply List.Forall_cons;[split;[exact T2|reflexivity]|].
 apply List.Forall_cons;[split;[exact T3|reflexivity]|].
 apply List.Forall_cons;[split;[exact T4|reflexivity]|].
 apply List.Forall_cons;[split;[exact T5|reflexivity]|].
 apply List.Forall_cons;[split;[exact T6|reflexivity]|].
 constructor. }
 have Equations:List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))nodes.
 { apply List.Forall_forall. intros st InNodes. have Actual:=member st InNodes.
   have Node:match st with Snode _ _=>true|_=>false end=true.
   { exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (erefl true:all(fun st=>match st with Snode _ _=>true|_=>false end)nodes=true)InNodes). }
   destruct st;try discriminate Node. exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (type_source_snode_pending _ _ _ Actual)). }
 have Value:=proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::] _ _ Frontier Equations(certificate (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 0) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 1) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 2) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 3) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 4) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 5) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 6) W0 W1 W2 W3 W4 W5 W6)).
 rewrite Value. unfold DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at.
 change(Store.acc 50293%num(ActualRegisterLane.ActualRegisterLane.lane_store view)++[::false]=DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))9 7).
 rewrite(DUTRVCPrimeFields.DUTRVCPrimeFields.field_50293 view). reflexivity.
Qed.
Lemma low_bits f : DUTCAndiControl.DUTCAndiControl.supported f=true ->
 low 2(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.mask32(DUTCAndiControl.DUTCAndiControl.selected f))=ones 2 /\
 low 2(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.literal32(DUTCAndiControl.DUTCAndiControl.selected f))=[::true;false].
Proof. destruct f;vm_compute;intro Supported;try discriminate Supported;split;reflexivity. Qed.
Theorem actual_write_enable {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) f :
 DUTCAndiControl.DUTCAndiControl.supported f=true ->
 DUTRVCBitwiseFunctionSelection.DUTRVCBitwiseFunctionSelection.pattern(DUTCAndiControl.DUTCAndiControl.selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 49905%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 intros Ordinary Pattern.
 have Class:=DUTCAndiControl.DUTCAndiControl.actual_class view f Ordinary Pattern.
 have All:=DUTDestinationControlBindings.DUTDestinationControlBindings.actual_equations choices phase previous inputs states view false.
 have N:=proj1(List.Forall_forall _ _)All _ (or_introl Logic.eq_refl).
 change(LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)49905%num(@Eprim_unop VarOrder.T(Uextr 2 2)(@Eref VarOrder.T 49965%num)))in N.
 destruct N as [_ [word [Eval Node]]].
 change(Some(extract 2 2(Store.acc 49965%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=Some word)in Eval.
 have Equal:=Some_inj Eval. subst word.
 change(Store.acc 49905%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(extract 2 2(Store.acc 49965%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Node.
 rewrite Class in Node.
 destruct f;cbn[DUTCAndiControl.DUTCAndiControl.supported]in Ordinary;try discriminate;
 destruct(is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))eqn:Fault;exact Node.
Qed.
Theorem actual_destination {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) f :
 DUTCAndiControl.DUTCAndiControl.supported f=true ->
 DUTRVCBitwiseFunctionSelection.DUTRVCBitwiseFunctionSelection.pattern(DUTCAndiControl.DUTCAndiControl.selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 3342%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 if is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))9 7else zeros 5.
Proof.
 intros Ordinary Pattern.
 have[Mask Literal]:=low_bits f Ordinary.
 have Bits:=DecoderMaskProjection.DecoderMaskProjection.masked_match_low 2 _ _ _ Mask Pattern.
 rewrite(low_low _ (erefl true:2<=32))Literal in Bits.
 have WordBits:low 2(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;false].
 { rewrite -(low_low _ (erefl true:2<=32))(ReferenceDUTBitwiseFunction.ReferenceDUTBitwiseFunction.source_word_low view)(low_low _ (erefl true:2<=32)). exact Bits. }
 have Plain:DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false(ActualRegisterLane.ActualRegisterLane.lane_store view)=true.
 { unfold DUTRawRegisterSource.DUTRawRegisterSource.is_compressed.
   have Extract:extract 1 0(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))=low 2(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view)) by symmetry;exact(@low_as_extract 2 _ (erefl true:0<2)).
   by rewrite Extract WordBits. }
 have Flag:Store.acc 50011%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] by rewrite(DUTRawRegisterSource.DUTRawRegisterSource.actual_compressed_flag_0 view)Plain.
 have All:=DUTDestinationControlBindings.DUTDestinationControlBindings.actual_equations choices phase previous inputs states view false.
 have N49905:=proj1(List.Forall_forall _ _)All _ (or_introl Logic.eq_refl).
 have N50256:=proj1(List.Forall_forall _ _)All _ (or_intror(or_introl Logic.eq_refl)).
 have N49999:=proj1(List.Forall_forall _ _)All _ (or_intror(or_intror(or_introl Logic.eq_refl))).
 have N49904:=proj1(List.Forall_forall _ _)All _ (or_intror(or_intror(or_intror(or_introl Logic.eq_refl)))).
 have [_ A49905]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N49905 Logic.eq_refl.
 have [_ A50256]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N50256 Logic.eq_refl.
 have Ident:Store.acc 50256%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 49905%num(ActualRegisterLane.ActualRegisterLane.lane_store view) by rewrite A50256 A49905.
 have Control:Store.acc 50256%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))].
 { rewrite Ident. exact(actual_write_enable view f Ordinary Pattern). }
 have T50263:=DUTBitwiseDestinationTypes.DUTBitwiseDestinationTypes.actual_type5 view 50263%num(or_introl Logic.eq_refl).
 have T49999:=DUTBitwiseDestinationTypes.DUTBitwiseDestinationTypes.actual_type5 view 49999%num(or_intror(or_introl Logic.eq_refl)).
 have N50262:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 50262%num(@Eprim_unop VarOrder.T(Uextr 11 7)(@Eref VarOrder.T 48390%num))ltac:(apply DUTBitwiseDestinationTypes.DUTBitwiseDestinationTypes.control_equation_pending;cbn[DUTBitwiseDestinationTypes.DUTBitwiseDestinationTypes.control_equation_statements List.In];tauto).
 have T50262:=proj1 N50262. change(TE.vtyp 50262%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5)in T50262.
 have A50262:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_node choices phase [::] _ _ 50262%num 48390%num 11 7 N50262.
 have [_ A49999]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N49999 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in A49999. cbn[LoFirrtl.type_of_fexpr]in A49999.
 rewrite T50263 T50262 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Flag ?zext0 in A49999.
 change(Store.acc 49999%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc 50263%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in A49999.
 have A49904:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.zero_right_gate choices phase [::] _ _ 49904%num 50256%num 49999%num T49999 N49904.
 have A50263:=actual_lookup view f Ordinary Pattern.
 have Fit:LoCircuit.LoCircuit.fit(Fuint 5)(DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))9 7)=DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))9 7.
 { apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. unfold DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index,DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.prime. by rewrite size_cat size_from_nat. }
 rewrite(proj2(DUTBitwiseDestinationPorts.DUTBitwiseDestinationPorts.actual_ports view))A49904 Control A49999 A50263.
 destruct(is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));cbn[is_zero];rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent ?Fit;reflexivity.
Qed.
Theorem actual_write_port {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)f :
 DUTCAndiControl.DUTCAndiControl.supported f=true ->
 DUTRVCBitwiseFunctionSelection.DUTRVCBitwiseFunctionSelection.pattern(DUTCAndiControl.DUTCAndiControl.selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 3343%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 intros Supported Pattern.
 rewrite(proj1(DUTBitwiseDestinationPorts.DUTBitwiseDestinationPorts.actual_ports view))(actual_write_enable view f Supported Pattern).
 destruct(is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity.
Qed.
Print Assumptions actual_destination.
Print Assumptions actual_write_port.
End DUTCAndiDestination.
