From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ADDIInstructionClassDecode ADDISelectedSourceFields ADDFunctionFaultClear DUTBitwiseFunctionSelection DUTBitwiseDestinationIndex DUTBitwiseDestinationTypes DUTBitwiseDestinationPorts DUTDestinationControlBindings DUTClassBitPatternTags DUTQueueFUDecoderRoute DUTDecoderLSUNonAtomic.
Module ADDICaptureWritebackFields.




Definition selected:=nth(NutProof.DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.Row 0%num 0%num 0[::]0[::])NutProof.DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.rows 0.
Lemma selected_member:List.In selected NutProof.DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.rows.
Proof. left;reflexivity. Qed.
Lemma prefix_disjoint:all(fun r=>andB(NutProof.DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.literal32 selected)(NutProof.DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.mask32 r)!=andB(NutProof.DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.literal32 r)(NutProof.DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.mask32 selected))(take 0 NutProof.DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.rows)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma table_split:NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table=take 0 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table++NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.Row(NutProof.DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.guard selected)64 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU0::drop 1 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table.
Proof. vm_compute;reflexivity. Qed.
Lemma prefix_guards:map NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(take 0 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table)=map NutProof.DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.guard(take 0 NutProof.DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.rows).
Proof. vm_compute;reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem pattern_selected:
 NutProof.ADDIInstructionClassDecode.ADDIInstructionClassDecode.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.pattern selected(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Pattern. rewrite(DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)in Pattern.
 apply(proj1(ADDISelectedSourceFields.ADDISelectedSourceFields.pattern_fit _))in Pattern.
 have Low:=f_equal(low 32)(elimT eqP Pattern).
 rewrite(low_low _ (erefl true:32<=64)) DecoderMaskProjection.DecoderMaskProjection.low_andB in Low.
 change(from_nat 32 19=andB(low 32(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(NutProof.DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.mask32 selected))in Low.
 exact(esym Low).
Qed.
Theorem normal_fu:
 NutProof.ADDIInstructionClassDecode.ADDIInstructionClassDecode.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 50655%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0.
Proof.
 move=>Pattern. have Match:=pattern_selected Pattern.
 have Selected:=NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.pattern_selected view selected selected_member Match.
 have Earlier:List.Forall(fun r=>is_zero(Store.acc(NutProof.DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take 0 NutProof.DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.rows).
 { apply List.Forall_forall. move=>r Member.
   have RM:=NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.in_take _ _ _ _ Member.
   have[SM _]:=proj1(List.Forall_forall _ _)NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.padded_rows selected selected_member.
   have[TM _]:=proj1(List.Forall_forall _ _)NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.padded_rows r RM.
   have Different:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ prefix_disjoint Member.
   case Active:(is_zero(Store.acc(NutProof.DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
   have Other:=NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.selected_pattern view r RM Active.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(NutProof.DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.mask32 selected)(NutProof.DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.mask32 r)(size_low _ _)SM TM.
   rewrite Match Other in Cross. by rewrite Cross eqxx in Different. }
 have Prefix:List.Forall(fun r=>is_zero(Store.acc(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take 0 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table).
 { apply List.Forall_forall. move=>r Member. have InMap:=List.in_map NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard _ _ Member.
   change(List.In(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)(map NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(take 0 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table)))in InMap. rewrite prefix_guards in InMap.
   apply List.in_map_iff in InMap as[b[Same BM]]. have Zero:=proj1(List.Forall_forall _ _)Earlier b BM. by rewrite Same in Zero. }
 have Active:is_zero(Store.acc(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.Row(NutProof.DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.guard selected)64 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU0))(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite /= Selected.
 have[_ FU]:=NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.first_hit _ (NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.Row(NutProof.DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.guard selected)64 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU0)(drop 1 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table) _ Prefix Active.
 rewrite -table_split in FU.
 have[_[Size Value]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_50655 view.
 rewrite(NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ Size)NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_table_fold FU in Value. exact Value.
Qed.
Theorem selected_fields:
 NutProof.ADDIInstructionClassDecode.ADDIInstructionClassDecode.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 49908%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 64 ->
 Store.acc 3342%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 3343%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\
 Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0.
Proof.
 move=>Pattern Function.
 have Clear:=ADDFunctionFaultClear.ADDFunctionFaultClear.selected_add_fault_clear view false Function.
 have Class:=NutProof.ADDIInstructionClassDecode.ADDIInstructionClassDecode.actual_class view false Pattern Clear.
 have ActualClass:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_class view false.
 change(Store.acc 49965%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(ActualRegisterLane.ActualRegisterLane.lane_store view)))in ActualClass.
 rewrite Class in ActualClass.
 have WriteNodes:=DUTDestinationControlBindings.DUTDestinationControlBindings.actual_equations choices phase previous inputs states view false.
 have N:=proj1(List.Forall_forall _ _)WriteNodes _ (or_introl Logic.eq_refl).
 change(LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)49905%num(@Eprim_unop VarOrder.T(Uextr 2 2)(@Eref VarOrder.T 49965%num)))in N.
 destruct N as[_[word[Eval Node]]]. change(Some(extract 2 2(Store.acc 49965%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=Some word)in Eval.
 have Equal:=Some_inj Eval. subst word.
 have WriteEnable:Store.acc 49905%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] by rewrite Node ActualClass.
 have WEN:Store.acc 3343%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] by rewrite(proj1(DUTBitwiseDestinationPorts.DUTBitwiseDestinationPorts.actual_ports view))WriteEnable.
 have Plain:=ADDISelectedSourceFields.ADDISelectedSourceFields.noncompressed false _ Pattern.
 have Flag:Store.acc 50011%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite(DUTRawRegisterSource.DUTRawRegisterSource.actual_compressed_flag_0 view)Plain.
 have Destination:Store.acc 3342%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { have All:=DUTDestinationControlBindings.DUTDestinationControlBindings.actual_equations choices phase previous inputs states view false.
 have N49905:=proj1(List.Forall_forall _ _)All _ (or_introl Logic.eq_refl).
 have N50256:=proj1(List.Forall_forall _ _)All _ (or_intror(or_introl Logic.eq_refl)).
 have N49999:=proj1(List.Forall_forall _ _)All _ (or_intror(or_intror(or_introl Logic.eq_refl))).
 have N49904:=proj1(List.Forall_forall _ _)All _ (or_intror(or_intror(or_intror(or_introl Logic.eq_refl)))).
 have [_ A49905]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N49905 Logic.eq_refl.
 have [_ A50256]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N50256 Logic.eq_refl.
 have Ident:Store.acc 50256%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 49905%num(ActualRegisterLane.ActualRegisterLane.lane_store view) by rewrite A50256 A49905.
 have Control:Store.acc 50256%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))].
 { rewrite Ident. by rewrite WriteEnable Clear. }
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
 rewrite Clear. cbn[is_zero]. rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent ?Fit;reflexivity.
 }
 have NormalFU:=normal_fu Pattern.
 have[_ Copy]:=NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.fault_copies view.
 have[_[Size Value]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view.
 have[_[NS NV]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_50655 view.
 rewrite(NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ NS)NormalFU in NV.
 rewrite(NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ Size)/DUTFUPriorityLane0.DUTFUPriorityLane0.value_49909 -NV Copy Clear in Value.
 have FU:Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0.
 { rewrite(DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function view false)(DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source view false)!ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent Value. reflexivity. }
 exact(conj Destination(conj WEN FU)).
Qed.
End Actual.
Print Assumptions selected_fields.
End ADDICaptureWritebackFields.
