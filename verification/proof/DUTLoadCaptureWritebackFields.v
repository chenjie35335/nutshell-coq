From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTMemoryLoadClass DUTMemoryZeroWriteOperandDecode DUTBitwiseDestinationTypes DUTBitwiseDestinationPorts DUTDestinationControlBindings DUTRawRegisterIndexSemantics DUTBitwiseImmediateI.
Module DUTLoadCaptureWritebackFields.






Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.

Lemma normal_class4_ports {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 49965%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4 4 ->
 Store.acc 50011%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 3342%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 48390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 3343%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Class Plain.
 have All:=DUTDestinationControlBindings.DUTDestinationControlBindings.actual_equations choices phase previous inputs states view false.
 have N49905:=proj1(List.Forall_forall _ _)All _ (or_introl Logic.eq_refl).
 have N50256:=proj1(List.Forall_forall _ _)All _ (or_intror(or_introl Logic.eq_refl)).
 have N49999:=proj1(List.Forall_forall _ _)All _ (or_intror(or_intror(or_introl Logic.eq_refl))).
 have N49904:=proj1(List.Forall_forall _ _)All _ (or_intror(or_intror(or_intror(or_introl Logic.eq_refl)))).
 have[_ Wen]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ N49905 Logic.eq_refl.
 have[_ Sel]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ N50256 Logic.eq_refl.
 have Enabled:Store.acc 49905%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { change(Store.acc 49905%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 2 2(Store.acc 49965%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Wen.
   rewrite Class in Wen. exact Wen. }
 have Selector:Store.acc 50256%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { change(Store.acc 50256%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 2 2(Store.acc 49965%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Sel.
   rewrite Class in Sel. exact Sel. }
 have T50263:=DUTBitwiseDestinationTypes.DUTBitwiseDestinationTypes.actual_type5 view 50263%num(or_introl Logic.eq_refl).
 have T49999:=DUTBitwiseDestinationTypes.DUTBitwiseDestinationTypes.actual_type5 view 49999%num(or_intror(or_introl Logic.eq_refl)).
 have N50262:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 50262%num(@Eprim_unop VarOrder.T(Uextr 11 7)(@Eref VarOrder.T 48390%num))
  ltac:(apply DUTBitwiseDestinationTypes.DUTBitwiseDestinationTypes.control_equation_pending;cbn[DUTBitwiseDestinationTypes.DUTBitwiseDestinationTypes.control_equation_statements List.In];tauto).
 have T50262:=proj1 N50262. change(TE.vtyp 50262%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5)in T50262.
 have Standard:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_node choices phase[::]_ _ 50262%num 48390%num 11 7 N50262.
 have[_ Destination]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ N49999 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Destination. cbn[LoFirrtl.type_of_fexpr]in Destination.
 rewrite T50263 T50262 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Plain ?zext0 in Destination.
 change(Store.acc 49999%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc 50262%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Destination.
 have Output:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.zero_right_gate choices phase[::]_ _ 49904%num 50256%num 49999%num T49999 N49904.
 have Fit:firrtl.LoCircuit.LoCircuit.fit(Fuint 5)(extract 11 7(Store.acc 48390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=extract 11 7(Store.acc 48390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. exact(size_extract 11 7 _). }
 split.
 - rewrite(proj2(DUTBitwiseDestinationPorts.DUTBitwiseDestinationPorts.actual_ports view))Output Selector Destination Standard.
   cbn[is_zero]. by rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent Fit.
 - by rewrite(proj1(DUTBitwiseDestinationPorts.DUTBitwiseDestinationPorts.actual_ports view))Enabled.
Qed.

Theorem actual_load_writeback_fields {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)size:
 size<7 ->NutProof.MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern size(Store.acc 48390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 1 ->
 Store.acc 3342%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 48390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 3343%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Bound Pattern FU.
 have Clear:=DUTMemoryZeroWriteOperandDecode.DUTMemoryZeroWriteOperandDecode.lsu_input_no_fault view FU.
 have Decoded:=DUTMemoryLoadClass.DUTMemoryLoadClass.load_decoded_class view size Bound Pattern.
 have Equation:=NutProof.DUTClassBitPatternTags.DUTClassBitPatternTags.actual_decoded_class view false.
 change(Store.acc 50658%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(NutProof.DUTClassBitPatternTags.DUTClassBitPatternTags.decode false(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Equation.
 rewrite Decoded in Equation.
 have ClassBound:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.decoded_class_bound(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 have Codes:=f_equal to_nat Equation. rewrite(@to_nat_from_nat_bounded 4 _ ClassBound)in Codes.
 have Decode:NutProof.DUTClassBitPatternTags.DUTClassBitPatternTags.decode false(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 4 by symmetry;exact Codes.
 have Tag:NutProof.DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)= 4.
 { unfold NutProof.DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class,NutProof.DUTClassBitPatternTags.DUTClassBitPatternTags.fault_id,DUTRawRegisterSource.DUTRawRegisterSource.instruction. by rewrite Clear Decode. }
 have Class:=NutProof.DUTClassBitPatternTags.DUTClassBitPatternTags.actual_class view false.
 change(Store.acc 49965%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(NutProof.DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Class.
 rewrite Tag in Class.
 have Low:low 2(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true].
 { rewrite -(low_low _ (erefl true:2<=32))(DUTBitwiseImmediateI.DUTBitwiseImmediateI.source_word_low view)(low_low _ (erefl true:2<=32)).
   exact(NutProof.MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.normal_low_two size _ Bound Pattern). }
 have Plain:DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=false.
 { unfold DUTRawRegisterSource.DUTRawRegisterSource.is_compressed. by rewrite -(@low_as_extract 2 _ (erefl true:0<2))Low eqxx. }
 have Flag:Store.acc 50011%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by rewrite(DUTRawRegisterSource.DUTRawRegisterSource.actual_compressed_flag_0 view)Plain.
 exact(normal_class4_ports view Class Flag).
Qed.
Print Assumptions actual_load_writeback_fields.
End DUTLoadCaptureWritebackFields.
