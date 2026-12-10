From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTLSUInnerLaunchBindings DUTLSUInnerLaunchTypes DUTLSUInnerStateTransition DUTLSUInnerStateCases ActualRegisterLane ParameterizedRFTransitionCone EffectiveWriteIntent DUTMemoryRequestRouting BooleanNodeZero.
Module DUTLSUInnerLaunchSource.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem next_busy_has_request {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0 ->
 is_zero(Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false ->
 is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=> Word Busy. case Request:(is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 have Alias:=DUTMemoryRequestRouting.DUTMemoryRequestRouting.output_reference view 44981%num 45255%num 1
 ltac:(cbn[DUTMemoryRequestRoutingBindings.DUTMemoryRequestRoutingBindings.statements List.In];tauto)
 ltac:(cbn[DUTMemoryRequestRoutingBindings.DUTMemoryRequestRoutingBindings.wires List.In];tauto).
 have Source:Store.acc 44981%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view)by rewrite Alias DUTMemoryRequestRouting.DUTMemoryRequestRouting.request_105_source.
 have Width:size(Store.acc 44981%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[bit Value]:=EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ Width.
 have Invalid:Store.acc 44981%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { destruct bit;last exact Value. rewrite -Source Value in Request. discriminate Request. }
 have T44947:TE.vtyp 44947%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSUInnerLaunchBindings.DUTLSUInnerLaunchBindings.wire_type;cbn[DUTLSUInnerLaunchBindings.DUTLSUInnerLaunchBindings.wires List.In];tauto. }
 have T44981:TE.vtyp 44981%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSUInnerLaunchBindings.DUTLSUInnerLaunchBindings.wire_type;cbn[DUTLSUInnerLaunchBindings.DUTLSUInnerLaunchBindings.wires List.In];tauto. }
 have T45514:TE.vtyp 45514%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSUInnerLaunchTypes.DUTLSUInnerLaunchTypes.node_type_1;cbn[DUTLSUInnerLaunchTypes.DUTLSUInnerLaunchTypes.targets_1 List.In];tauto. }
 have T45516:TE.vtyp 45516%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSUInnerLaunchTypes.DUTLSUInnerLaunchTypes.node_type_1;cbn[DUTLSUInnerLaunchTypes.DUTLSUInnerLaunchTypes.targets_1 List.In];tauto. }
 have T45474:TE.vtyp 45474%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSUInnerLaunchTypes.DUTLSUInnerLaunchTypes.node_type_1;cbn[DUTLSUInnerLaunchTypes.DUTLSUInnerLaunchTypes.targets_1 List.In];tauto. }
 have T45513:TE.vtyp 45513%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSUInnerLaunchTypes.DUTLSUInnerLaunchTypes.node_type_1;cbn[DUTLSUInnerLaunchTypes.DUTLSUInnerLaunchTypes.targets_1 List.In];tauto. }
 have N45514:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45514%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 44947%num)(@Eref VarOrder.T 44981%num))ltac:(apply DUTLSUInnerLaunchBindings.DUTLSUInnerLaunchBindings.member_pending;cbn[DUTLSUInnerLaunchBindings.DUTLSUInnerLaunchBindings.statements List.In];tauto).
 have Z45514:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45514%num 44947%num 44981%num T44947 T44981(or_intror Invalid)N45514.
 have N45516:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45516%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 44947%num)(@Eref VarOrder.T 44981%num))ltac:(apply DUTLSUInnerLaunchBindings.DUTLSUInnerLaunchBindings.member_pending;cbn[DUTLSUInnerLaunchBindings.DUTLSUInnerLaunchBindings.statements List.In];tauto).
 have Z45516:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45516%num 44947%num 44981%num T44947 T44981(or_intror Invalid)N45516.
 have N45512:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45512%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 45514%num)(@Eref VarOrder.T 45513%num))ltac:(apply DUTLSUInnerLaunchBindings.DUTLSUInnerLaunchBindings.member_pending;cbn[DUTLSUInnerLaunchBindings.DUTLSUInnerLaunchBindings.statements List.In];tauto).
 have Z45512:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45512%num 45514%num 45513%num T45514 T45513(or_introl Z45514)N45512.
 have N45515:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45515%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 45516%num)(@Eref VarOrder.T 45474%num))ltac:(apply DUTLSUInnerLaunchBindings.DUTLSUInnerLaunchBindings.member_pending;cbn[DUTLSUInnerLaunchBindings.DUTLSUInnerLaunchBindings.statements List.In];tauto).
 have Z45515:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45515%num 45516%num 45474%num T45516 T45474(or_introl Z45516)N45515.
 have CurrentWidth:size(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by rewrite Word size_from_nat.
 have Next:=DUTLSUInnerStateTransition.DUTLSUInnerStateTransition.next_state view CurrentWidth.
 have Case:=DUTLSUInnerStateCases.DUTLSUInnerStateCases.mode_0 view Word.
 rewrite Case Z45512 Z45515 in Next.
 case Reset:(is_zero(Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next;rewrite Next in Busy;discriminate Busy.
Qed.
Print Assumptions next_busy_has_request.
End DUTLSUInnerLaunchSource.
