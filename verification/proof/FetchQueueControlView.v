From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require FetchQueueFields FetchQueueOutputs FetchQueueControl FetchQueueRegisterBindings DUTFrontendPipelineBits.
Module FetchQueueControlView.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids TE.vtyp.
Ltac field := apply FetchQueueFields.FetchQueueFields.field_type;cbn[FetchQueueFields.FetchQueueFields.typed_fields List.In];tauto.
Ltac pending := eapply FetchQueueFields.FetchQueueFields.connection_pending;cbn[FetchQueueFields.FetchQueueFields.connections List.In];tauto.
Theorem actual_frontier {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) head tail maybe :
 head<4 ->tail<4 ->
 Store.acc 47263%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 head ->
 Store.acc 47261%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 tail ->
 Store.acc 47259%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::maybe] ->
 exists valid ready flush reset,
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(FetchQueueControl.FetchQueueControl.frontier head tail maybe valid ready flush) /\
 Store.acc 46399%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::reset].
Proof. intros Head Tail HeadWord TailWord FullWord.
 have Frontier:ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(FetchQueueOutputs.FetchQueueOutputs.frontier head tail maybe).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,FetchQueueOutputs.FetchQueueOutputs.frontier.
 constructor;[split;[field|exact HeadWord]|]. constructor;[split;[field|exact TailWord]|]. constructor;[split;[field|exact FullWord]|constructor]. }
 have [T47774 V47774]:=FetchQueueOutputs.FetchQueueOutputs.actual_control view head tail maybe 47774%num(Fuint 1)[::~~FetchQueueRingAlgebra.FetchQueueRingAlgebra.full head tail maybe]Head Tail Frontier ltac:(cbn[FetchQueueOutputs.FetchQueueOutputs.targets List.In];tauto).
 have W46587:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46587%num 47774%num 1 ltac:(pending)ltac:(field).
 rewrite V47774 in W46587. change(Store.acc 46587%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~FetchQueueRingAlgebra.FetchQueueRingAlgebra.full head tail maybe])in W46587.
 have [T47773 V47773]:=FetchQueueOutputs.FetchQueueOutputs.actual_control view head tail maybe 47773%num(Fuint 1)[::~~FetchQueueRingAlgebra.FetchQueueRingAlgebra.empty head tail maybe]Head Tail Frontier ltac:(cbn[FetchQueueOutputs.FetchQueueOutputs.targets List.In];tauto).
 have W46569:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46569%num 47773%num 1 ltac:(pending)ltac:(field).
 rewrite V47773 in W46569. change(Store.acc 46569%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~FetchQueueRingAlgebra.FetchQueueRingAlgebra.empty head tail maybe])in W46569.
 have [valid validWord]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 46398%num 46397%num ltac:(pending)ltac:(field).
 have [ready readyWord]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 46318%num 46317%num ltac:(pending)ltac:(field).
 have [flush flushWord]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 46316%num 46315%num ltac:(pending)ltac:(field).
 have [reset resetWord]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 46399%num 1343%num ltac:(pending)ltac:(field).
 exists valid,ready,flush,reset. split;last exact resetWord.
 unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,FetchQueueControl.FetchQueueControl.frontier.
 constructor;[split;[field|exact HeadWord]|].
 constructor;[split;[field|exact TailWord]|].
 constructor;[split;[field|exact FullWord]|].
 constructor;[split;[field|exact flushWord]|].
 constructor;[split;[field|exact validWord]|].
 constructor;[split;[field|exact readyWord]|].
 constructor;[split;[field|exact W46587]|].
 constructor;[split;[field|exact W46569]|].
 constructor.
Qed.
Theorem actual_next {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) head tail maybe :
 head<4 ->tail<4 ->
 Store.acc 47263%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 head ->
 Store.acc 47261%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 tail ->
 Store.acc 47259%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::maybe] ->
 exists valid ready flush reset,
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(FetchQueueControl.FetchQueueControl.frontier head tail maybe valid ready flush) /\
 Store.acc 46399%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::reset] /\
Store.acc 47263%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2(FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next reset flush head(FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid)) /\
Store.acc 47261%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2(FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next reset flush tail(FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue head tail maybe ready)) /\
Store.acc 47259%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::FetchQueueRingAlgebra.FetchQueueRingAlgebra.full_next reset flush maybe(FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid)(FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue head tail maybe ready)].
Proof. intros Head Tail HeadWord TailWord FullWord.
 have [valid[ready[flush[reset[Frontier Reset]]]]]:=actual_frontier view head tail maybe Head Tail HeadWord TailWord FullWord.
 have [T47263 V47263]:=FetchQueueControl.FetchQueueControl.actual_control view head tail maybe valid ready flush 47262%num(Fuint 2)(from_nat 2(FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next false flush head(FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid)))Head Tail Frontier ltac:(cbn[FetchQueueControl.FetchQueueControl.targets List.In];tauto).
 have [word47263[Value47263 Next47263]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view 47263%num 2 46400%num
FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_suffix FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_drive_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_drive_suffix FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_driver_body FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_drive_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_reg_member FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_before FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_after FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_drive_after.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_driver_body choices phase [::](LoFormalExpr.LoFormalExpr.ConnectionBody 47263%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(erefl true))in Value47263.
 unfold FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_driver_body in Value47263. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value47263. cbn[LoFirrtl.type_of_fexpr]in Value47263. rewrite T47263 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Reset V47263 in Value47263.
 have Result47263:Store.acc 47263%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2(FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next reset flush head(FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid)).
 { rewrite Next47263. inversion Value47263;subst word47263.
 destruct head as[|[|[|[|head]]]];try (change(head<0=true)in Head;rewrite ltn0 in Head;discriminate).
 all: destruct tail as[|[|[|[|tail]]]];try (change(tail<0=true)in Tail;rewrite ltn0 in Tail;discriminate).
 all: destruct maybe,valid,ready,flush,reset;reflexivity. }
 have [T47261 V47261]:=FetchQueueControl.FetchQueueControl.actual_control view head tail maybe valid ready flush 47260%num(Fuint 2)(from_nat 2(FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next false flush tail(FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue head tail maybe ready)))Head Tail Frontier ltac:(cbn[FetchQueueControl.FetchQueueControl.targets List.In];tauto).
 have [word47261[Value47261 Next47261]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view 47261%num 2 46400%num
FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_suffix FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_drive_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_drive_suffix FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_driver_body FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_drive_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_reg_member FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_before FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_after FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_drive_after.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_driver_body choices phase [::](LoFormalExpr.LoFormalExpr.ConnectionBody 47261%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(erefl true))in Value47261.
 unfold FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_driver_body in Value47261. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value47261. cbn[LoFirrtl.type_of_fexpr]in Value47261. rewrite T47261 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Reset V47261 in Value47261.
 have Result47261:Store.acc 47261%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2(FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next reset flush tail(FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue head tail maybe ready)).
 { rewrite Next47261. inversion Value47261;subst word47261.
 destruct head as[|[|[|[|head]]]];try (change(head<0=true)in Head;rewrite ltn0 in Head;discriminate).
 all: destruct tail as[|[|[|[|tail]]]];try (change(tail<0=true)in Tail;rewrite ltn0 in Tail;discriminate).
 all: destruct maybe,valid,ready,flush,reset;reflexivity. }
 have [T47259 V47259]:=FetchQueueControl.FetchQueueControl.actual_control view head tail maybe valid ready flush 47258%num(Fuint 1)([::FetchQueueRingAlgebra.FetchQueueRingAlgebra.full_next false flush maybe(FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid)(FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue head tail maybe ready)])Head Tail Frontier ltac:(cbn[FetchQueueControl.FetchQueueControl.targets List.In];tauto).
 have [word47259[Value47259 Next47259]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view 47259%num 1 46400%num
FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_suffix FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_drive_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_drive_suffix FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_driver_body FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_drive_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_reg_member FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_before FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_after FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_drive_after.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_driver_body choices phase [::](LoFormalExpr.LoFormalExpr.ConnectionBody 47259%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(erefl true))in Value47259.
 unfold FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_driver_body in Value47259. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value47259. cbn[LoFirrtl.type_of_fexpr]in Value47259. rewrite T47259 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Reset V47259 in Value47259.
 have Result47259:Store.acc 47259%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::FetchQueueRingAlgebra.FetchQueueRingAlgebra.full_next reset flush maybe(FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid)(FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue head tail maybe ready)].
 { rewrite Next47259. inversion Value47259;subst word47259.
 destruct head as[|[|[|[|head]]]];try (change(head<0=true)in Head;rewrite ltn0 in Head;discriminate).
 all: destruct tail as[|[|[|[|tail]]]];try (change(tail<0=true)in Tail;rewrite ltn0 in Tail;discriminate).
 all: destruct maybe,valid,ready,flush,reset;reflexivity. }
 exists valid,ready,flush,reset. exact(conj Frontier(conj Reset(conj Result47263(conj Result47261 Result47259)))).
Qed.
Print Assumptions actual_next.
End FetchQueueControlView.
