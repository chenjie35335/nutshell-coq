From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ADDCaptureWritebackFields.
Module PlainCaptureZeroDestination.
Module D:=ADDInstructionClassDecode.ADDInstructionClassDecode.
Theorem actual_zero_destination {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 extract 1 0(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true] ->
 extract 11 7(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=zeros 5 ->
 Store.acc 3342%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 5.
Proof.
 move=>LowTwo Zero.
 have Plain:DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false(ActualRegisterLane.ActualRegisterLane.lane_store view)=false.
 { unfold DUTRawRegisterSource.DUTRawRegisterSource.is_compressed. by rewrite LowTwo eqxx. }
 have Flag:Store.acc 50011%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite(DUTRawRegisterSource.DUTRawRegisterSource.actual_compressed_flag_0 view)Plain.
 have Destination:Store.acc 3342%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 5.
 { have All:=DUTDestinationControlBindings.DUTDestinationControlBindings.actual_equations choices phase previous inputs states view false.
 have N49999:=proj1(List.Forall_forall _ _)All _ (or_intror(or_intror(or_introl Logic.eq_refl))).
 have N49904:=proj1(List.Forall_forall _ _)All _ (or_intror(or_intror(or_intror(or_introl Logic.eq_refl)))).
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
 rewrite(proj2(DUTBitwiseDestinationPorts.DUTBitwiseDestinationPorts.actual_ports view))A49904 A49999 A50262 Zero.
 case:(is_zero(Store.acc 50256%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));vm_compute;reflexivity.
 }
 exact Destination.
Qed.
Print Assumptions actual_zero_destination.
End PlainCaptureZeroDestination.
