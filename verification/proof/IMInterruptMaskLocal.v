From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTFrontendOpcodeBindings ActualFlatEdgeView ActualRegisterLane.
From NutProof Require Import IMInterruptMaskBindings DUTSoftwareCSRTypes InterruptPayloadScalarBindings InterruptPayloadEXHistory InterruptPayloadQueueWrite ValueFlowCertificates ValueFlowTypedTargets.
From NutProof Require MscratchWriteOwnerSignal ReferenceMemoryZeroWriteValues ParameterizedRFTransitionCone MscratchWriteOwnerZero DUTLSUMisalignmentStable.
Module IMInterruptMaskLocal.









Definition fields:seq nat:=iota 0 12.
Definition decoder_frontier:seq(VarOrder.T*(fgtyp*bits)):=[::(48349%num,(Fuint 12,zeros 12))].
Definition decoder_targets:seq(VarOrder.T*(fgtyp*bits)):=map(fun field=>(InterruptPayloadQueueWrite.InterruptPayloadQueueWrite.input0_field field,(Fuint 1,[::false])))fields.
Lemma decoder_certificate:all(fun target=>NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target target.1 target.2.1 target.2.2(NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow decoder_frontier NutProof.InterruptPayloadScalarBindings.InterruptPayloadScalarBindings.decoder_nodes))decoder_targets=true.
Proof. vm_compute;reflexivity. Qed.
Definition captured_frontier:seq(VarOrder.T*(fgtyp*bits)):=map(fun field=>(InterruptPayloadEXHistory.InterruptPayloadEXHistory.sink field,(Fuint 1,[::false])))fields.
Lemma captured_declared:all(fun field=>(InterruptPayloadEXHistory.InterruptPayloadEXHistory.sink field,Fuint 1)\in NutProof.InterruptPayloadScalarBindings.InterruptPayloadScalarBindings.declared_fields)fields=true.
Proof. vm_compute;reflexivity. Qed.
Lemma captured_certificate:NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 42657%num(Fuint 1)[::false](NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow captured_frontier NutProof.InterruptPayloadScalarBindings.InterruptPayloadScalarBindings.current_nodes)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma field_member field:field<12 ->List.In field fields.
Proof. destruct field as[|[|[|[|[|[|[|[|[|[|[|[|field]]]]]]]]]]]];move=>Bound;try discriminate;cbn[fields iota List.In];tauto. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target.
Ltac member:=apply NutProof.IMInterruptMaskBindings.IMInterruptMaskBindings.pending;cbn[NutProof.IMInterruptMaskBindings.IMInterruptMaskBindings.statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem decoder_vector_zero:
 Store.acc 41887%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->
 Store.acc 48349%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 12.
Proof.
 move=>MIE.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43383%num(@Eprim_unop VarOrder.T(Uextr 11 0)(@Eref VarOrder.T 41887%num))ltac:(member).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 rewrite DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 have MIEType:=DUTSoftwareCSRTypes.DUTSoftwareCSRTypes.field_type view 41887%num ltac:(cbn[DUTSoftwareCSRTypes.DUTSoftwareCSRTypes.fields List.In];tauto).
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite ?MIEType MIE in Value.
 have Z43383:is_zero(Store.acc 43383%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite Value. vm_compute;reflexivity. }
 have Z43347:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43347%num 43383%num 43382%num ltac:(member)Z43383.
 have Z42037:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 42037%num 43347%num 43346%num ltac:(member)Z43347.
 have Z41666:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero view 41666%num 42037%num ltac:(member)Z42037.
 have Z8147:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero view 8147%num 41666%num ltac:(member)Z41666.
 have Z1779:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero view 1779%num 8147%num ltac:(member)Z8147.
 have Z1300:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_ref_zero view 1300%num 1779%num ltac:(member)Z1779.
 have Z1301:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero view 1301%num 1300%num ltac:(member)Z1300.
 have Z46401:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero view 46401%num 1301%num ltac:(member)Z1301.
 have Z48349:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero view 48349%num 46401%num ltac:(member)Z46401.
 have OutputType:=NutProof.InterruptPayloadScalarBindings.InterruptPayloadScalarBindings.declared_type view 48349%num(Fuint 12)ltac:(cbn[NutProof.InterruptPayloadScalarBindings.InterruptPayloadScalarBindings.declared_fields List.In];tauto).
 have Output:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 48349%num 46401%num 12 ltac:(member)OutputType.
 have Width:size(Store.acc 48349%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 12.
 { rewrite Output NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
 have Zero:=is_zero_zeros Z48349. by rewrite Width in Zero.
Qed.
Theorem decoder_fields_zero:
 Store.acc 48349%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 12 ->
 forall field,field<12 ->Store.acc(InterruptPayloadQueueWrite.InterruptPayloadQueueWrite.input0_field field)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Zero field Bound.
 have Front:NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)decoder_frontier.
 { constructor.
   - split;[exact(NutProof.InterruptPayloadScalarBindings.InterruptPayloadScalarBindings.declared_type view 48349%num(Fuint 12)ltac:(cbn[NutProof.InterruptPayloadScalarBindings.InterruptPayloadScalarBindings.declared_fields List.In];tauto))|exact Zero].
   - constructor. }
 have Member:List.In(InterruptPayloadQueueWrite.InterruptPayloadQueueWrite.input0_field field,(Fuint 1,[::false]))decoder_targets.
 { apply List.in_map_iff. exists field. split;[reflexivity|exact(field_member field Bound)]. }
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ decoder_certificate Member.
 exact(proj2(NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound decoder_frontier NutProof.InterruptPayloadScalarBindings.InterruptPayloadScalarBindings.decoder_nodes _ _ _ choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)Front(NutProof.InterruptPayloadScalarBindings.InterruptPayloadScalarBindings.decoder_equations view)Check)).
Qed.
Theorem captured_raise_intr_zero:
 (forall field,field<12 ->Store.acc(InterruptPayloadEXHistory.InterruptPayloadEXHistory.sink field)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]) ->
 Store.acc 42657%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Zero.
 have Front:NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)captured_frontier.
 { apply List.Forall_forall. move=>fact Member. apply List.in_map_iff in Member as[field[Same In]]. subst fact.
   have Field:field<12.
   { cbn[fields iota List.In]in In. repeat destruct In as[Same|In];try contradiction;subst field;reflexivity. }
   split.
   - apply NutProof.InterruptPayloadScalarBindings.InterruptPayloadScalarBindings.declared_type. apply InterruptPayloadQueueWrite.InterruptPayloadQueueWrite.member_list.
     exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ captured_declared In).
   - exact(Zero field Field). }
 exact(proj2(NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound captured_frontier NutProof.InterruptPayloadScalarBindings.InterruptPayloadScalarBindings.current_nodes 42657%num(Fuint 1)[::false]choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)Front(NutProof.InterruptPayloadScalarBindings.InterruptPayloadScalarBindings.current_equations view)captured_certificate)).
Qed.
Theorem report_source_zero:
 Store.acc 42657%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 is_zero(Store.acc 41923%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Raise.
 have ZRaise:is_zero(Store.acc 42657%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Raise;reflexivity.
 have Z42656:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 42656%num 42657%num 41496%num ltac:(member)ZRaise.
 have Z42655:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 42655%num 42656%num 41543%num ltac:(member)Z42656.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41923%num(@Emux VarOrder.T(@Eref VarOrder.T 42655%num)(@Eref VarOrder.T 42654%num)(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(member).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 rewrite Value. apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 cbn[LoFirrtl.type_of_fexpr]. rewrite Z42655.
 destruct(TE.vtyp 42654%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view));
 first[apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext;vm_compute;reflexivity|reflexivity].
Qed.
End Actual.
Print Assumptions decoder_vector_zero.
Print Assumptions decoder_fields_zero.
Print Assumptions captured_raise_intr_zero.
Print Assumptions report_source_zero.
End IMInterruptMaskLocal.
