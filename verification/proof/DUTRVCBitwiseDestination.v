From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTRVCBitwiseClass DUTDestinationControlBindings.
From NutProof Require DUTRVCDestinationLookup DUTBitwiseDestinationTypes DUTBitwiseDestinationPorts DUTRawRegisterIndexSemantics.
Module DUTRVCBitwiseDestination.
Theorem actual_write_enable {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) f :
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 DUTRVCBitwiseFunctionSelection.DUTRVCBitwiseFunctionSelection.pattern(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 49905%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 intros Ordinary Pattern.
 have Class:=DUTRVCBitwiseClass.DUTRVCBitwiseClass.actual_class view f Ordinary Pattern.
 have All:=DUTDestinationControlBindings.DUTDestinationControlBindings.actual_equations choices phase previous inputs states view false.
 have N:=proj1(List.Forall_forall _ _)All _ (or_introl Logic.eq_refl).
 change(LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)49905%num(@Eprim_unop VarOrder.T(Uextr 2 2)(@Eref VarOrder.T 49965%num)))in N.
 destruct N as [_ [word [Eval Node]]].
 change(Some(extract 2 2(Store.acc 49965%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=Some word)in Eval.
 have Equal:=Some_inj Eval. subst word.
 change(Store.acc 49905%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(extract 2 2(Store.acc 49965%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Node.
 rewrite Class in Node.
 destruct f;cbn[DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported]in Ordinary;try discriminate;
 destruct(is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))eqn:Fault;exact Node.
Qed.
Theorem actual_destination {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) f :
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 DUTRVCBitwiseFunctionSelection.DUTRVCBitwiseFunctionSelection.pattern(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 3342%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 if is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))9 7else zeros 5.
Proof.
 intros Ordinary Pattern.
 have[Mask Literal]:=DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.low_bits f Ordinary.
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
 have A50263:=DUTRVCDestinationLookup.DUTRVCDestinationLookup.actual_lookup view f Ordinary Pattern.
 have Fit:LoCircuit.LoCircuit.fit(Fuint 5)(DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))9 7)=DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))9 7.
 { apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. unfold DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index,DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.prime. by rewrite size_cat size_from_nat. }
 rewrite(proj2(DUTBitwiseDestinationPorts.DUTBitwiseDestinationPorts.actual_ports view))A49904 Control A49999 A50263.
 destruct(is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));cbn[is_zero];rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent ?Fit;reflexivity.
Qed.
Theorem actual_write_port {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)f :
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 DUTRVCBitwiseFunctionSelection.DUTRVCBitwiseFunctionSelection.pattern(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 3343%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 intros Supported Pattern.
 rewrite(proj1(DUTBitwiseDestinationPorts.DUTBitwiseDestinationPorts.actual_ports view))(actual_write_enable view f Supported Pattern).
 destruct(is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity.
Qed.
Print Assumptions actual_destination.
Print Assumptions actual_write_port.
End DUTRVCBitwiseDestination.
