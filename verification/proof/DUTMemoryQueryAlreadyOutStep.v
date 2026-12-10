From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMemoryQueryAlreadyOutCarry DUTMemoryQueryAlreadyOutFlowBindings DUTMemoryArbiterHandshake MemoryQueueStateCarry.
Module DUTMemoryQueryAlreadyOutStep.
Definition next_flag(store:Store.t):bool:=
 if lsb(Store.acc 3700%num store)then ~~lsb(Store.acc 3616%num store)else lsb(Store.acc 3542%num store).
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac typ:=apply DUTMemoryQueryAlreadyOutFlowBindings.DUTMemoryQueryAlreadyOutFlowBindings.wire_type;cbn[DUTMemoryQueryAlreadyOutFlowBindings.DUTMemoryQueryAlreadyOutFlowBindings.wires List.In];tauto.
Let T3542:TE.vtyp 3542%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T3616:TE.vtyp 3616%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T3700:TE.vtyp 3700%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T107:TE.vtyp 107%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let N3705:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3705%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (3616%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryQueryAlreadyOutFlowBindings.DUTMemoryQueryAlreadyOutFlowBindings.statement_by_index 0(erefl true)).
Let N3704:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3704%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3700%num)) (@Eref VarOrder.T (3705%num))))(DUTMemoryQueryAlreadyOutFlowBindings.DUTMemoryQueryAlreadyOutFlowBindings.statement_by_index 1(erefl true)).
Let N3701:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3701%num ((@Emux VarOrder.T (@Eref VarOrder.T (3704%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (3542%num))))(DUTMemoryQueryAlreadyOutFlowBindings.DUTMemoryQueryAlreadyOutFlowBindings.statement_by_index 2(erefl true)).
Let N3703:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3703%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3616%num)) (@Eref VarOrder.T (3700%num))))(DUTMemoryQueryAlreadyOutFlowBindings.DUTMemoryQueryAlreadyOutFlowBindings.statement_by_index 3(erefl true)).
Let N3702:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3702%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3542%num)) (@Eref VarOrder.T (3703%num))))(DUTMemoryQueryAlreadyOutFlowBindings.DUTMemoryQueryAlreadyOutFlowBindings.statement_by_index 4(erefl true)).
Let N3541:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3541%num ((@Emux VarOrder.T (@Eref VarOrder.T (3702%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (3701%num))))(DUTMemoryQueryAlreadyOutFlowBindings.DUTMemoryQueryAlreadyOutFlowBindings.statement_by_index 5(erefl true)).
Let T3705:TE.vtyp 3705%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. have Ty:=proj1 N3705. cbn[LoFirrtl.type_of_fexpr]in Ty. exact Ty. Qed.
Let T3701:TE.vtyp 3701%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. have Ty:=proj1 N3701. cbn[LoFirrtl.type_of_fexpr]in Ty. rewrite ?T3542 in Ty. exact Ty. Qed.
Let T3541:TE.vtyp 3541%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. have Ty:=proj1 N3541. cbn[LoFirrtl.type_of_fexpr]in Ty. rewrite ?T3701 in Ty. exact Ty. Qed.
Let T3704:TE.vtyp 3704%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(proj1(DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 3704%num 3700%num 3705%num T3700 T3705 N3704)). Qed.
Let T3703:TE.vtyp 3703%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(proj1(DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 3703%num 3616%num 3700%num T3616 T3700 N3703)). Qed.
Let T3702:TE.vtyp 3702%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(proj1(DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 3702%num 3542%num 3703%num T3542 T3703 N3702)). Qed.
Theorem raw_next_flag:Store.acc 3541%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::next_flag(ActualRegisterLane.ActualRegisterLane.lane_store view)].
Proof.
 have ReadyAlias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 3616%num 3615%num 1(DUTMemoryQueryAlreadyOutFlowBindings.DUTMemoryQueryAlreadyOutFlowBindings.statement_by_index 6(erefl true))T3616.
 have ReadyWidth:size(Store.acc 3616%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite ReadyAlias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[ready ReadyWord]:=MemoryQueueStateCarry.MemoryQueueStateCarry.singleton_of_size _ ReadyWidth.
 have[_ Zero]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3705%num _ N3705(erefl true).
 rewrite value_binary in Zero. cbn[LoFirrtl.type_of_fexpr]in Zero.
 rewrite T3616 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ReadyWord in Zero.
 have ReadyZero:Store.acc 3705%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~ready].
 { destruct ready;exact Zero. }
 have[_ SetFlag]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 3704%num 3700%num 3705%num T3700 T3705 N3704.
 rewrite ReadyZero DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.singleton_lsb in SetFlag.
 have[_ Fire]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 3703%num 3616%num 3700%num T3616 T3700 N3703.
 rewrite ReadyWord DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.singleton_lsb in Fire.
 have[_ ClearFlag]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 3702%num 3542%num 3703%num T3542 T3703 N3702.
 rewrite Fire DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.singleton_lsb in ClearFlag.
 have[_ Mid]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3701%num _ N3701(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Mid. cbn[LoFirrtl.type_of_fexpr]in Mid.
 rewrite T3542 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?maxnn ?Nat.max_id -?subnE ?subnn ?zext0 in Mid.
 have[_ Raw]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3541%num _ N3541(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Raw. cbn[LoFirrtl.type_of_fexpr]in Raw.
 rewrite T3701 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?maxnn ?Nat.max_id -?subnE ?subnn ?zext0 in Raw.
 rewrite Raw Mid ClearFlag SetFlag. unfold next_flag.
 rewrite ReadyWord DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.singleton_lsb.
 destruct ready;
 case Out:(lsb(Store.acc 3700%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));
 case Old:(lsb(Store.acc 3542%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));
 cbn[is_zero];rewrite !DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.fit_one !DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.singleton_lsb ?Old ?Out;reflexivity.
Qed.
Lemma next_register_as_raw:
 Store.acc 3542%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 107%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3541%num(ActualRegisterLane.ActualRegisterLane.lane_store view))else[::false].
Proof.
 have[word[Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view(DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.reg DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.AlreadyOut)(DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.width DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.AlreadyOut)(DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.clock DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.AlreadyOut)(DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.decl_prefix DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.AlreadyOut)(DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.decl_suffix DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.AlreadyOut)(DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.drive_prefix DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.AlreadyOut)(DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.drive_suffix DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.AlreadyOut)(DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.drive_body DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.AlreadyOut)(DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.decl_split DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.AlreadyOut)(DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.drive_split DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.AlreadyOut)(DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.reg_member DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.AlreadyOut)(DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.decl_before DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.AlreadyOut)(DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.decl_after DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.AlreadyOut)(DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.drive_after DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.AlreadyOut).
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value(DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.drive_body DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.AlreadyOut)choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody 3542%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(erefl true))in Value.
 unfold DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.drive_body in Value. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite T3541 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?maxnn ?Nat.max_id -?subnE ?subnn ?zext0 in Value.
 have Same:=Some_inj Value. rewrite -Same in Next.
 cbn[DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.reg DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.width]in Next.
 case Reset:(is_zero(Store.acc 107%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next |- *;exact Next.
Qed.
Theorem actual_next_flag:
 Store.acc 3542%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 107%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then[::next_flag(ActualRegisterLane.ActualRegisterLane.lane_store view)]else[::false].
Proof. rewrite next_register_as_raw raw_next_flag. case(is_zero(Store.acc 107%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity. Qed.
Theorem out_fire_next_false:
 Store.acc 3616%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->Store.acc 3700%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 3542%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
Proof. move=> Ready Out. rewrite actual_next_flag /next_flag Ready Out. case(is_zero(Store.acc 107%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity. Qed.
Theorem false_quiet_next_false:
 Store.acc 3542%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->Store.acc 3700%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 3542%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
Proof. move=> Old Out. rewrite actual_next_flag /next_flag Old Out. case(is_zero(Store.acc 107%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity. Qed.
End Actual.
Print Assumptions actual_next_flag.
Print Assumptions out_fire_next_false.
Print Assumptions false_quiet_next_false.
End DUTMemoryQueryAlreadyOutStep.
