From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTMemoryReportRequestOwner DUTLSURequestOwner DUTMemoryRequestRouting DUTMemoryFunctionSelectedKind DUTMemoryRequestReportCapture DUTLSUFunctionWidth DUTLSUMisalignmentBindings DUTMemoryArbiterHandshake EXMemoryReportJointWitness SevenBitProjection.
Module DUTMemoryFunctionSelectedKindRequest.
Lemma bit3_extract word : LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.eunop_op(Uextr 3 3)(Fuint 7)(LoCircuit.LoCircuit.fit(Fuint 7)word))=
 [::nth false(LoCircuit.LoCircuit.fit(Fuint 7)word)3].
Proof. rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !SevenBitProjection.SevenBitProjection.low7_fields. reflexivity. Qed.
Local Opaque TE.vtyp.
Ltac owner_member:=apply DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.member_pending;cbn[DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.statements List.In];tauto.
Ltac owner_wire:=apply DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.wire_type;cbn[DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.wires List.In];tauto.
Ltac owner_node:=apply DUTLSURequestOwnerTypes.DUTLSURequestOwnerTypes.node_type;cbn[DUTLSURequestOwnerTypes.DUTLSURequestOwnerTypes.targets List.In];tauto.
Ltac member:=apply DUTMemoryRequestReportCaptureBindings.DUTMemoryRequestReportCaptureBindings.control_equation_pending;cbn[DUTMemoryRequestReportCaptureBindings.DUTMemoryRequestReportCaptureBindings.control_equation_statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Definition field_type:=DUTMemoryRequestReportCapture.DUTMemoryRequestReportCapture.field_type view.
Ltac ftype:=apply field_type;cbn[DUTMemoryRequestReportCaptureBindings.DUTMemoryRequestReportCaptureBindings.fields List.In];tauto.
Lemma request_inner_valid : is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 44959%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 intros Active.
 have T44959:TE.vtyp 44959%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by owner_wire.
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44959%num 44958%num 1 ltac:(owner_member)T44959.
 have Width:size(Store.acc 44959%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 destruct(EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ Width) as[bit Word].
 destruct bit;first exact Word.
 have First:=DUTLSURequestOwner.DUTLSURequestOwner.and_false view 45430%num 44959%num 45431%num
 ltac:(cbn[DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.statements List.In];tauto)T44959 ltac:(owner_node)Word.
 have Second:=DUTLSURequestOwner.DUTLSURequestOwner.and_false view 45428%num 45430%num 45429%num
 ltac:(cbn[DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.statements List.In];tauto)ltac:(owner_node)ltac:(owner_node)First.
 have Last:=DUTLSURequestOwner.DUTLSURequestOwner.and_false view 45255%num 45428%num 45427%num
 ltac:(cbn[DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.statements List.In];tauto)ltac:(owner_node)ltac:(owner_node)Second.
 rewrite(DUTMemoryRequestRouting.DUTMemoryRequestRouting.request_105_source view)Last in Active. discriminate Active.
Qed.
Lemma write_guard :
 Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;false] ->
 is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 45295%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 [::nth false(LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 7966%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))3].
Proof.
 intros Idle Active.
 have Valid:=request_inner_valid Active.
 have Function:=DUTLSUFunctionWidth.DUTLSUFunctionWidth.idle_function_is_ex_function view Idle.
 have T44954:TE.vtyp 44954%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7.
 { apply DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.wire_type;cbn[DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.wires List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45519%num(@Eprim_unop VarOrder.T(Uextr 3 3)(@Eref VarOrder.T 44954%num))
 ltac:(apply DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.member_pending;cbn[DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.statements List.In];tauto).
 have T45519:TE.vtyp 45519%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { have Typ:=proj1 Node. cbn[LoFirrtl.type_of_fexpr]in Typ. exact Typ. }
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ Node Logic.eq_refl.
 change(Store.acc 45519%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.eunop_op(Uextr 3 3)(TE.vtyp 44954%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))(Store.acc 44954%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Value.
 rewrite T44954 Function bit3_extract in Value.
 have T44959:TE.vtyp 44959%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by owner_wire.
 have Guard:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45295%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 44959%num)(@Eref VarOrder.T 45519%num))
 ltac:(apply DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.member_pending;cbn[DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.statements List.In];tauto).
 have[_ Equation]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 45295%num 44959%num 45519%num T44959 T45519 Guard.
 rewrite Valid Value in Equation. exact Equation.
Qed.
Lemma command_from_guard write :
 Store.acc 45295%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::write] ->
 Store.acc 99%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTMemoryRequestCaptureFlow.DUTMemoryRequestCaptureFlow.command write.
Proof.
 intros Guard.
 have Eq:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45252%num (@Emux VarOrder.T(@Eref VarOrder.T 45295%num)(@Econst VarOrder.T(Fuint 1)[::true])(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(member).
 have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] _ _ 45252%num 45295%num 1 [::true][::false](erefl 1)(erefl 1)Eq.
 change(Store.acc 45252%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=(if ~~is_zero(Store.acc 45295%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then[::true]else[::false]))in Value.
 rewrite Guard in Value.
 have Word:Store.acc 45252%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::write] by destruct write;exact Value.
 have [word [Eval Sink]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 44978%num (@Eprim_unop VarOrder.T(Upad 4)(@Eref VarOrder.T 45252%num))ltac:(member).
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value (@Eprim_unop VarOrder.T(Upad 4)(@Eref VarOrder.T 45252%num)) choices phase [::] _ _ _ (erefl true)) in Eval.
 have Equal:=Some_inj Eval. rewrite -Equal in Sink.
 change(Store.acc 44978%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(TE.vtyp 44978%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))(LoFirrtl.eunop_op(Upad 4)(TE.vtyp 45252%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))(Store.acc 45252%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Sink.
 rewrite Typed Word (field_type 44978%num (Fuint 4) ltac:(cbn[DUTMemoryRequestReportCaptureBindings.DUTMemoryRequestReportCaptureBindings.fields List.In];tauto)) in Sink.
 have Pad:Store.acc 44978%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTMemoryRequestCaptureFlow.DUTMemoryRequestCaptureFlow.command write by destruct write;exact Sink.
 have C1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41688%num 44978%num 4 ltac:(member)ltac:(ftype).
 have C2:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8171%num 41688%num 4 ltac:(member)ltac:(ftype).
 have C3:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 99%num 8171%num 4 ltac:(member)ltac:(ftype).
 rewrite C3 C2 C1 Pad. destruct write;reflexivity.
Qed.
Definition function_write := nth false(LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 7966%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))3.
Theorem request_kind_values :
 Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;false] ->
 is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 1835%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~function_write] /\
 Store.acc 1852%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::function_write].
Proof.
 intros Idle Active.
 have Guard:=write_guard Idle Active.
 have Command:=command_from_guard function_write Guard.
 have[request Request]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 105%num 8174%num ltac:(member)ltac:(ftype).
 have Req:Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { destruct request;first exact Request. rewrite Request in Active. discriminate Active. }
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(DUTMemoryRequestCaptureFlow.DUTMemoryRequestCaptureFlow.capture_frontier function_write).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,DUTMemoryRequestCaptureFlow.DUTMemoryRequestCaptureFlow.capture_frontier.
   constructor;first(split;[ftype|exact Req]). constructor;first(split;[ftype|exact Command]). constructor. }
 exact(DUTMemoryRequestCaptureFlow.DUTMemoryRequestCaptureFlow.capture_values choices phase [::] _ _ function_write Front(DUTMemoryReportRequestTypes.DUTMemoryReportRequestTypes.equations choices phase previous inputs states view)).
Qed.
Theorem advance_capture_kind k tokens entry e :
 Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;false] ->
 is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry=Some e ->
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e=function_write.
Proof.
 intros Idle Active Recorded.
 have[Read Write]:=request_kind_values Idle Active.
 unfold EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance in Recorded.
 rewrite Read Write in Recorded.
 destruct(is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Recorded;last discriminate Recorded.
 destruct function_write;inversion Recorded;reflexivity.
Qed.
Theorem capture_gate_kind e :
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e=ActualRegisterLane.ActualRegisterLane.lane_store view ->
 EXMemoryReportJointWitness.EXMemoryReportJointWitness.capture_gate e ->
 Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;false] ->
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e=function_write.
Proof.
 intros Same Gate Idle.
 have Capture:(~~is_zero(Store.acc 1835%num(ActualRegisterLane.ActualRegisterLane.lane_store view))||
 ~~is_zero(Store.acc 1852%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=true.
 { rewrite -Same. destruct Gate as[Reset [[Kind Read]|[Kind[Read Write]]]].
   - by rewrite Read.
   - by rewrite Write orbT. }
 have Active:=DUTMemoryReportRequestOwner.DUTMemoryReportRequestOwner.capture_has_request view Capture.
 have[ReadValue WriteValue]:=request_kind_values Idle Active.
 destruct Gate as[Reset [[Kind Read]|[Kind[Read Write]]]].
 - rewrite Same ReadValue in Read. destruct function_write;first discriminate Read. exact Kind.
 - rewrite Same WriteValue in Write. destruct function_write;last discriminate Write. exact Kind.
Qed.
End Actual.
Print Assumptions request_kind_values.
Print Assumptions advance_capture_kind.
Print Assumptions capture_gate_kind.
End DUTMemoryFunctionSelectedKindRequest.
