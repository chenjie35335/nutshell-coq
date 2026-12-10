From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMemoryQueryAlreadyOutStep DUTMemoryOutputQueryClearBindings DUTMemoryRequestPipelineControl DUTMemoryArbiterHandshake MemoryQueueStateCarry.
Module DUTMemoryQueryAlreadyOutObserve.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac captype:=apply DUTMemoryOutputQueryClearBindings.DUTMemoryOutputQueryClearBindings.wire_type;cbn[DUTMemoryOutputQueryClearBindings.DUTMemoryOutputQueryClearBindings.wires List.In];tauto.
Let T3700:TE.vtyp 3700%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. captype. Qed.
Let T3715:TE.vtyp 3715%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. captype. Qed.
Let T3616:TE.vtyp 3616%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. captype. Qed.
Theorem capture_fire_words:
 is_zero(Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 3700%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\Store.acc 3616%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=> Active.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3724%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 3700%num)(@Eref VarOrder.T 3715%num))(DUTMemoryOutputQueryClearBindings.DUTMemoryOutputQueryClearBindings.statement_by_index 0(erefl true)).
 have[_ Value]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 3724%num 3700%num 3715%num T3700 T3715 Node.
 have Both:lsb(Store.acc 3700%num(ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 3715%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite Value in Active. case Bit:(lsb(Store.acc 3700%num(ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 3715%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Active;first exact Bit. discriminate Active. }
 have /andP[OutBit ReadyBit]:=Both.
 have AliasOut:=DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.alias_3700 view.
 have OutWidth:size(Store.acc 3700%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite AliasOut ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[ob Out]:=MemoryQueueStateCarry.MemoryQueueStateCarry.singleton_of_size _ OutWidth.
 have OneOut:Store.acc 3700%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { destruct ob;first exact Out. rewrite Out in OutBit. discriminate OutBit. }
 have AliasReady:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 3715%num 3589%num 1(DUTMemoryOutputQueryClearBindings.DUTMemoryOutputQueryClearBindings.statement_by_index 7(erefl true))T3715.
 have ReadyWidth:size(Store.acc 3715%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite AliasReady ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[rb ReadyWord]:=MemoryQueueStateCarry.MemoryQueueStateCarry.singleton_of_size _ ReadyWidth.
 have OneReady:Store.acc 3715%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { destruct rb;first exact ReadyWord. rewrite ReadyWord in ReadyBit. discriminate ReadyBit. }
 have NMux:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3615%num(@Emux VarOrder.T(@Eref VarOrder.T 3707%num)(@Econst VarOrder.T(Fuint 1)[::true])(@Eref VarOrder.T 3715%num))(DUTMemoryOutputQueryClearBindings.DUTMemoryOutputQueryClearBindings.statement_by_index 1(erefl true)).
 have[_ Ready]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3615%num _ NMux(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Ready. cbn[LoFirrtl.type_of_fexpr]in Ready.
 rewrite T3715 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal OneReady ?maxnn ?Nat.max_id -?subnE ?subnn ?zext0 in Ready.
 have One3615:Store.acc 3615%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { case Guard:(is_zero(Store.acc 3707%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Ready;exact Ready. }
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 3616%num 3615%num 1(DUTMemoryOutputQueryClearBindings.DUTMemoryOutputQueryClearBindings.statement_by_index 2(erefl true))T3616.
 split;first exact OneOut. by rewrite Alias One3615.
Qed.
Theorem capture_next_false:
 is_zero(Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 3542%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
Proof. move=> Active. have[Out Ready]:=capture_fire_words Active. exact(DUTMemoryQueryAlreadyOutStep.DUTMemoryQueryAlreadyOutStep.out_fire_next_false view Ready Out). Qed.
Theorem no_query_output_zero:
 is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->Store.acc 3700%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Empty.
 have Input:Store.acc 3622%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by rewrite(DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.alias_3622 view)(DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.fit_one_zero _ Empty).
 have T3622:TE.vtyp 3622%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTMemoryRequestPipelineControlBindings.DUTMemoryRequestPipelineControlBindings.wire_type;cbn[DUTMemoryRequestPipelineControlBindings.DUTMemoryRequestPipelineControlBindings.wires List.In];tauto. }
 have T4952:TE.vtyp 4952%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTMemoryRequestPipelineControlTypes.DUTMemoryRequestPipelineControlTypes.node_type;cbn[DUTMemoryRequestPipelineControlTypes.DUTMemoryRequestPipelineControlTypes.targets List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4325%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 3622%num)(@Eref VarOrder.T 4952%num))ltac:(apply DUTMemoryRequestPipelineControlBindings.DUTMemoryRequestPipelineControlBindings.member_pending;cbn[DUTMemoryRequestPipelineControlBindings.DUTMemoryRequestPipelineControlBindings.statements List.In];tauto).
 have Zero:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4325%num 3622%num 4952%num T3622 T4952(or_introl Input)Node.
 by rewrite(DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.alias_3700 view)Zero.
Qed.
Theorem empty_false_next_false:
 is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->Store.acc 3542%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 3542%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
Proof. move=> Empty Old. exact(DUTMemoryQueryAlreadyOutStep.DUTMemoryQueryAlreadyOutStep.false_quiet_next_false view Old(no_query_output_zero Empty)). Qed.
End Actual.
Print Assumptions capture_next_false.
Print Assumptions empty_false_next_false.
End DUTMemoryQueryAlreadyOutObserve.
