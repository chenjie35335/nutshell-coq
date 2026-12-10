From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTInstructionAccessFaultBindings EffectiveWriteIntent ImmediatePayloadNodeSemantics DUTMisalignmentException NutCoreValidIfEdgeTypes ReferenceRFSharedTypeCertificates.
Module DUTInstructionAccessFault.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Ltac member := apply DUTInstructionAccessFaultBindings.DUTInstructionAccessFaultBindings.control_equation_pending;cbn[DUTInstructionAccessFaultBindings.DUTInstructionAccessFaultBindings.control_equation_statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma field_type id : id \in DUTInstructionAccessFaultBindings.DUTInstructionAccessFaultBindings.fields=true -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 intro Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as[table Run].
 have Check:=DUTInstructionAccessFaultBindings.DUTInstructionAccessFaultBindings.canonical_fields. unfold DUTInstructionAccessFaultBindings.DUTInstructionAccessFaultBindings.checked_fields in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check (ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member).
 move/eqP:Found=>Found.
 exact(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id(Fuint 1)Found).
Qed.
Theorem access_fault_characterization :
 Store.acc 48497%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 [:: ~~is_zero(extract 38 32(Store.acc 48389%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) && is_zero(Store.acc 48350%num(ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 have [vm VM]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 48350%num 46402%num ltac:(member)(field_type 48350%num (erefl true)).
 have Eq49960:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 49960%num (@Eprim_unop VarOrder.T(Uextr 38 32)(@Eref VarOrder.T 48389%num))ltac:(member).
 have [_ Extract]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 49960%num 48389%num 38 32 Eq49960.
 have Eq49958:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 49958%num (@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 49960%num))ltac:(member).
 have [T49958 E49958]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 49958%num _ Eq49958 (erefl true).
 change(TE.vtyp 49958%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T49958.
 change(Store.acc 49958%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::foldr orb false(Store.acc 49960%num(ActualRegisterLane.ActualRegisterLane.lane_store view))])in E49958.
 rewrite Extract DUTMisalignmentException.DUTMisalignmentException.fold_or_zero in E49958.
 change(Store.acc 49958%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[:: ~~is_zero(extract 38 32(Store.acc 48389%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))])in E49958.
 have Eq49959:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 49959%num (@Eref VarOrder.T 48350%num)ltac:(member).
 have [T49959 E49959]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 49959%num _ Eq49959 (erefl true).
 cbn[LoFirrtl.type_of_fexpr]in T49959,E49959.
 rewrite(field_type 48350%num (erefl true))in T49959,E49959.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref VM in E49959.
 change(Store.acc 49959%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::vm])in E49959.
 have Eq49957:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 49957%num (@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 49959%num)(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(member).
 have [T49957 E49957]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 49957%num _ Eq49957 (erefl true).
 change(TE.vtyp 49957%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T49957.
 rewrite value_binary in E49957. cbn[LoFirrtl.type_of_fexpr]in E49957.
 rewrite T49959 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E49959 in E49957.
 have Disabled:Store.acc 49957%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[:: ~~vm] by destruct vm;exact E49957.
 have Mask:=EffectiveWriteIntent.EffectiveWriteIntent.band_value view 49925%num 49958%num 49957%num (~~is_zero(extract 38 32(Store.acc 48389%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))(~~vm)ltac:(member)T49958 T49957 E49958 Disabled.
 have Output:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 48497%num 49925%num 1 ltac:(member)(field_type 48497%num (erefl true)).
 rewrite Output Mask VM. destruct vm;reflexivity.
Qed.
End Actual.
Print Assumptions access_fault_characterization.
End DUTInstructionAccessFault.
