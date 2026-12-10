From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTBitwiseDestinationTypes DUTBitwiseDestinationPorts DUTBitwiseDestinationValues DUTBitwiseImmediateI DUTDestinationControlBindings DUTRawRegisterIndexSemantics.
Module DUTBitwiseDestinationIndex.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem actual_destination {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) f :
 ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.pattern(DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 3342%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 if is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then extract 11 7(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view))else zeros 5.
Proof.
 intros Ordinary Pattern.
 have[Mask Literal]:=DUTBitwiseImmediateI.DUTBitwiseImmediateI.pattern_bits f Ordinary.
 have Bits:=DecoderMaskProjection.DecoderMaskProjection.masked_match_low 2 _ _ _ Mask Pattern.
 rewrite(low_low _ (erefl true:2<=32))Literal in Bits.
 have WordBits:low 2(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true].
 { rewrite -(low_low _ (erefl true:2<=32))(DUTBitwiseImmediateI.DUTBitwiseImmediateI.source_word_low view)(low_low _ (erefl true:2<=32)). exact Bits. }
 have Plain:DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false(ActualRegisterLane.ActualRegisterLane.lane_store view)=false.
 { unfold DUTRawRegisterSource.DUTRawRegisterSource.is_compressed.
   have Extract:extract 1 0(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))=low 2(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view)) by symmetry;exact(@low_as_extract 2 _ (erefl true:0<2)).
   by rewrite Extract WordBits eqxx. }
 have Flag:Store.acc 50011%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite(DUTRawRegisterSource.DUTRawRegisterSource.actual_compressed_flag_0 view)Plain.
 have All:=DUTDestinationControlBindings.DUTDestinationControlBindings.actual_equations choices phase previous inputs states view false.
 have N49905:=proj1(List.Forall_forall _ _)All _ (or_introl Logic.eq_refl).
 have N50256:=proj1(List.Forall_forall _ _)All _ (or_intror(or_introl Logic.eq_refl)).
 have N49999:=proj1(List.Forall_forall _ _)All _ (or_intror(or_intror(or_introl Logic.eq_refl))).
 have N49904:=proj1(List.Forall_forall _ _)All _ (or_intror(or_intror(or_intror(or_introl Logic.eq_refl)))).
 have [_ A49905]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N49905 Logic.eq_refl.
 have [_ A50256]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N50256 Logic.eq_refl.
 have Ident:Store.acc 50256%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 49905%num(ActualRegisterLane.ActualRegisterLane.lane_store view) by rewrite A50256 A49905.
 have Control:Store.acc 50256%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))].
 { rewrite Ident. exact(DUTBitwiseDestinationValues.DUTBitwiseDestinationValues.actual_write_enable view f Ordinary Pattern). }
 have T50263:=DUTBitwiseDestinationTypes.DUTBitwiseDestinationTypes.actual_type5 view 50263%num(or_introl Logic.eq_refl).
 have T49999:=DUTBitwiseDestinationTypes.DUTBitwiseDestinationTypes.actual_type5 view 49999%num(or_intror(or_introl Logic.eq_refl)).
 have N50262:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 50262%num(@Eprim_unop VarOrder.T(Uextr 11 7)(@Eref VarOrder.T 48390%num))ltac:(apply DUTBitwiseDestinationTypes.DUTBitwiseDestinationTypes.control_equation_pending;cbn[DUTBitwiseDestinationTypes.DUTBitwiseDestinationTypes.control_equation_statements List.In];tauto).
 have T50262:=proj1 N50262. change(TE.vtyp 50262%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5)in T50262.
 have A50262:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_node choices phase [::] _ _ 50262%num 48390%num 11 7 N50262.
 have [_ A49999]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N49999 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in A49999. cbn[LoFirrtl.type_of_fexpr]in A49999.
 rewrite T50263 T50262 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Flag ?zext0 in A49999.
 change(Store.acc 49999%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc 50262%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in A49999.
 have A49904:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.zero_right_gate choices phase [::] _ _ 49904%num 50256%num 49999%num T49999 N49904.
 have Fit:LoCircuit.LoCircuit.fit(Fuint 5)(extract 11 7(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=extract 11 7(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract. }
 rewrite(proj2(DUTBitwiseDestinationPorts.DUTBitwiseDestinationPorts.actual_ports view))A49904 Control A49999 A50262.
 destruct(is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));cbn[is_zero];rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent ?Fit;reflexivity.
Qed.
Print Assumptions actual_destination.
End DUTBitwiseDestinationIndex.
