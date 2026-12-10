From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTDecoderSourceFaultBindings DUTInstructionAccessFault DUTMisalignmentException DUTTrapRedirect EffectiveWriteIntent ImmediatePayloadNodeSemantics NutCoreValidIfEdgeTypes ReferenceRFSharedTypeCertificates.
Module DUTDecoderSourceFault.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Ltac member := apply DUTDecoderSourceFaultBindings.DUTDecoderSourceFaultBindings.control_equation_pending;cbn[DUTDecoderSourceFaultBindings.DUTDecoderSourceFaultBindings.control_equation_statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma field_type id typ : List.In (id,typ) DUTDecoderSourceFaultBindings.DUTDecoderSourceFaultBindings.fields -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 intro Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as[table Run].
 have Check:=DUTDecoderSourceFaultBindings.DUTDecoderSourceFaultBindings.canonical_fields. unfold DUTDecoderSourceFaultBindings.DUTDecoderSourceFaultBindings.checked_fields in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member.
 move/eqP:Found=>Found.
 exact(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id typ Found).
Qed.
Ltac ftype := apply field_type;cbn[DUTDecoderSourceFaultBindings.DUTDecoderSourceFaultBindings.fields List.In];tauto.
Theorem fault_characterization :
 Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 [:: (~~is_zero(Store.acc 48349%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) || ~~is_zero(Store.acc 48372%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) || ~~is_zero(Store.acc 48497%num(ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 have IRQ:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 48349%num 46401%num 12 ltac:(member)ltac:(ftype).
 have Width:size(Store.acc 48349%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 12.
 { rewrite IRQ ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
 have Eq49966:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 49966%num (@Eref VarOrder.T 48349%num)ltac:(member).
 have [T49966 V49966]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 49966%num _ Eq49966 (erefl true).
 cbn[LoFirrtl.type_of_fexpr]in T49966,V49966.
 rewrite(field_type 48349%num(Fuint 12)ltac:(cbn[DUTDecoderSourceFaultBindings.DUTDecoderSourceFaultBindings.fields List.In];tauto))in T49966,V49966.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Width)in V49966.
 have Eq50661:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 50661%num (@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 49966%num))ltac:(member).
 have [T50661 V50661]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 50661%num _ Eq50661 (erefl true).
 change(TE.vtyp 50661%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T50661.
 change(Store.acc 50661%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::foldr orb false(Store.acc 49966%num(ActualRegisterLane.ActualRegisterLane.lane_store view))])in V50661.
 rewrite V49966 DUTMisalignmentException.DUTMisalignmentException.fold_or_zero in V50661.
 change(Store.acc 50661%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[:: ~~is_zero(Store.acc 48349%num(ActualRegisterLane.ActualRegisterLane.lane_store view))])in V50661.
 have Eq49964:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 49964%num (@Eref VarOrder.T 50661%num)ltac:(member).
 have [T49964 V49964]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 49964%num _ Eq49964 (erefl true).
 cbn[LoFirrtl.type_of_fexpr]in T49964,V49964. rewrite T50661 in T49964,V49964.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V50661 in V49964.
 change(Store.acc 49964%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[:: ~~is_zero(Store.acc 48349%num(ActualRegisterLane.ActualRegisterLane.lane_store view))])in V49964.
 have [pf PF]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 48372%num 46465%num ltac:(member)ltac:(ftype).
 have [access Access]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 48497%num 49925%num ltac:(member)ltac:(ftype).
 have First:=DUTTrapRedirect.DUTTrapRedirect.bor_value view 50660%num 49964%num 48372%num (~~is_zero(Store.acc 48349%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) pf ltac:(member)T49964 ltac:(ftype)V49964 PF.
 have Eq50660:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 50660%num (@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 49964%num)(@Eref VarOrder.T 48372%num))ltac:(member).
 have [T50660 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 50660%num _ Eq50660 (erefl true).
 cbn[LoFirrtl.type_of_fexpr]in T50660. rewrite T49964 (field_type 48372%num(Fuint 1)ltac:(cbn[DUTDecoderSourceFaultBindings.DUTDecoderSourceFaultBindings.fields List.In];tauto))in T50660.
 change(TE.vtyp 50660%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T50660.
 have Second:=DUTTrapRedirect.DUTTrapRedirect.bor_value view 50659%num 50660%num 48497%num ((~~is_zero(Store.acc 48349%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) || pf) access ltac:(member)T50660 ltac:(ftype)First Access.
 rewrite Second PF Access. destruct pf,access;reflexivity.
Qed.
Theorem fault_clear_characterization :
 is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=
 ((is_zero(Store.acc 48349%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) && is_zero(Store.acc 48372%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) &&
 (is_zero(extract 38 32(Store.acc 48389%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) || ~~is_zero(Store.acc 48350%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 rewrite fault_characterization (DUTInstructionAccessFault.DUTInstructionAccessFault.access_fault_characterization view).
 destruct(is_zero(Store.acc 48349%num(ActualRegisterLane.ActualRegisterLane.lane_store view))),
 (is_zero(Store.acc 48372%num(ActualRegisterLane.ActualRegisterLane.lane_store view))),
 (is_zero(extract 38 32(Store.acc 48389%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))),
 (is_zero(Store.acc 48350%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity.
Qed.
End Actual.
Print Assumptions fault_characterization.
Print Assumptions fault_clear_characterization.
End DUTDecoderSourceFault.
