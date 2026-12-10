From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMemoryRequestReportCaptureBindings DUTMemoryRequestCaptureFlow DUTMemoryReportRequestTypes EffectiveWriteIntent ImmediatePayloadNodeSemantics NutCoreValidIfEdgeTypes ReferenceRFSharedTypeCertificates.
Module DUTMemoryRequestReportCapture.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Ltac member := apply DUTMemoryRequestReportCaptureBindings.DUTMemoryRequestReportCaptureBindings.control_equation_pending;cbn[DUTMemoryRequestReportCaptureBindings.DUTMemoryRequestReportCaptureBindings.control_equation_statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma field_type id typ : List.In (id,typ) DUTMemoryRequestReportCaptureBindings.DUTMemoryRequestReportCaptureBindings.fields -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 intro Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as[table Run].
 have Check:=DUTMemoryRequestReportCaptureBindings.DUTMemoryRequestReportCaptureBindings.canonical_fields. unfold DUTMemoryRequestReportCaptureBindings.DUTMemoryRequestReportCaptureBindings.checked_fields in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member.
 move/eqP:Found=>Found.
 exact(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id typ Found).
Qed.
Ltac ftype := apply field_type;cbn[DUTMemoryRequestReportCaptureBindings.DUTMemoryRequestReportCaptureBindings.fields List.In];tauto.
Lemma command_form : exists write, Store.acc 99%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTMemoryRequestCaptureFlow.DUTMemoryRequestCaptureFlow.command write.
Proof.
 have Eq:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45252%num (@Emux VarOrder.T(@Eref VarOrder.T 45295%num)(@Econst VarOrder.T(Fuint 1)[::true])(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(member).
 have [Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] _ _ 45252%num 45295%num 1 [::true][::false](erefl 1)(erefl 1)Eq.
 set write := ~~is_zero(Store.acc 45295%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 have Word:Store.acc 45252%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::write].
 { change(Store.acc 45252%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=(if write then [::true] else [::false]))in Value. rewrite Value. destruct write;reflexivity. }
 have [word [Eval Sink]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 44978%num (@Eprim_unop VarOrder.T(Upad 4)(@Eref VarOrder.T 45252%num))ltac:(member).
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value (@Eprim_unop VarOrder.T(Upad 4)(@Eref VarOrder.T 45252%num)) choices phase [::] _ _ _ (erefl true)) in Eval.
 have Equal:=Some_inj Eval. rewrite -Equal in Sink.
 change(Store.acc 44978%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(TE.vtyp 44978%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))(LoFirrtl.eunop_op(Upad 4)(TE.vtyp 45252%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))(Store.acc 45252%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Sink.
 rewrite Typed Word (field_type 44978%num (Fuint 4) ltac:(cbn[DUTMemoryRequestReportCaptureBindings.DUTMemoryRequestReportCaptureBindings.fields List.In];tauto)) in Sink.
 have Pad:Store.acc 44978%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTMemoryRequestCaptureFlow.DUTMemoryRequestCaptureFlow.command write by destruct write;exact Sink.
 have C1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41688%num 44978%num 4 ltac:(member)ltac:(ftype).
 have C2:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8171%num 41688%num 4 ltac:(member)ltac:(ftype).
 have C3:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 99%num 8171%num 4 ltac:(member)ltac:(ftype).
 exists write. rewrite C3 C2 C1 Pad. destruct write;reflexivity.
Qed.
Theorem request_has_capture :
 is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 (~~is_zero(Store.acc 1835%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) || ~~is_zero(Store.acc 1852%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=true.
Proof.
 intro Active. destruct command_form as[write Command].
 have [request Request]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 105%num 8174%num ltac:(member)ltac:(ftype).
 have Req:Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { destruct request;first exact Request. rewrite Request in Active. discriminate. }
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(DUTMemoryRequestCaptureFlow.DUTMemoryRequestCaptureFlow.capture_frontier write).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,DUTMemoryRequestCaptureFlow.DUTMemoryRequestCaptureFlow.capture_frontier.
   constructor;first(split;[ftype|exact Req]). constructor;first(split;[ftype|exact Command]). constructor. }
 have Equations:=DUTMemoryReportRequestTypes.DUTMemoryReportRequestTypes.equations choices phase previous inputs states view.
 have [Read Write]:=DUTMemoryRequestCaptureFlow.DUTMemoryRequestCaptureFlow.capture_values choices phase [::] _ _ write Front Equations.
 rewrite Read Write. destruct write;reflexivity.
Qed.
End Actual.
Print Assumptions command_form.
Print Assumptions request_has_capture.
End DUTMemoryRequestReportCapture.
