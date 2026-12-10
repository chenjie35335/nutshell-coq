From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane CSRRegisterSourceKindDecode CSRRegisterSourceKindWord DUTClassBitPatternTags DUTBitwiseDestinationTypes DUTBitwiseDestinationPorts DUTDestinationControlBindings DUTRawRegisterIndexSemantics ParameterizedRFTransitionCone.
Module CSRDestinationCapture.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem actual_class {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) op :
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 49965%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(if is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then 4 else 0).
Proof.
 move=> Class Pattern.
 rewrite(DUTClassBitPatternTags.DUTClassBitPatternTags.actual_class view false).
 unfold DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class.
 rewrite(CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.csr_class op _ Class Pattern).
 reflexivity.
Qed.
Theorem actual_write_enable {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) op :
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 49905%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 move=> Class Pattern. have ClassValue:=actual_class view op Class Pattern.
 have All:=DUTDestinationControlBindings.DUTDestinationControlBindings.actual_equations choices phase previous inputs states view false.
 have N:=proj1(List.Forall_forall _ _)All _ (or_introl Logic.eq_refl).
 change(LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)49905%num(@Eprim_unop VarOrder.T(Uextr 2 2)(@Eref VarOrder.T 49965%num)))in N.
 destruct N as [_ [word [Eval Node]]].
 change(Some(extract 2 2(Store.acc 49965%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=Some word)in Eval.
 have Equal:=Some_inj Eval. subst word.
 change(Store.acc 49905%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(extract 2 2(Store.acc 49965%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Node.
 rewrite ClassValue in Node.
 destruct(is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Node.
Qed.
Theorem actual_destination {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) op :
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 3342%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 if is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then extract 11 7(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view))else zeros 5.
Proof.
 move=> Class Pattern.
 have Plain:=CSRRegisterSourceKindWord.CSRRegisterSourceKindWord.noncompressed op false (ActualRegisterLane.ActualRegisterLane.lane_store view) Class Pattern.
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
 { rewrite Ident. exact(actual_write_enable view op Class Pattern). }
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
Theorem capture_write_enable {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) op :
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 3343%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 move=> Class Pattern.
 rewrite(proj1(DUTBitwiseDestinationPorts.DUTBitwiseDestinationPorts.actual_ports view))(actual_write_enable view op Class Pattern).
 by destruct(is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Qed.
Print Assumptions actual_destination.
Print Assumptions capture_write_enable.
End CSRDestinationCapture.
