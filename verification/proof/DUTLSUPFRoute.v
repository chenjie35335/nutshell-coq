From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTLSUPFRouteBindings DUTMemoryRequestPipelineSuccessfulNextFault.
Module DUTLSUPFRoute.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let T3643:TE.vtyp 3643%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.wire_type;cbn[DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.wires List.In];tauto. Qed.
Let T3642:TE.vtyp 3642%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.wire_type;cbn[DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.wires List.In];tauto. Qed.
Let T1055:TE.vtyp 1055%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.wire_type;cbn[DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.wires List.In];tauto. Qed.
Let T1053:TE.vtyp 1053%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.wire_type;cbn[DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.wires List.In];tauto. Qed.
Let T1741:TE.vtyp 1741%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.wire_type;cbn[DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.wires List.In];tauto. Qed.
Let T1050:TE.vtyp 1050%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.wire_type;cbn[DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.wires List.In];tauto. Qed.
Let T7937:TE.vtyp 7937%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.wire_type;cbn[DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.wires List.In];tauto. Qed.
Let T41561:TE.vtyp 41561%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.wire_type;cbn[DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.wires List.In];tauto. Qed.
Let T44943:TE.vtyp 44943%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.wire_type;cbn[DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.wires List.In];tauto. Qed.
Let T44973:TE.vtyp 44973%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.wire_type;cbn[DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.wires List.In];tauto. Qed.
Lemma alias_3643:Store.acc 3643%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 4302%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 3643%num 4302%num 1(DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.statement_by_index 0(erefl true))T3643). Qed.
Lemma alias_3642:Store.acc 3642%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 4300%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 3642%num 4300%num 1(DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.statement_by_index 1(erefl true))T3642). Qed.
Lemma alias_1055:Store.acc 1055%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3643%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1055%num 3643%num 1(DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.statement_by_index 2(erefl true))T1055). Qed.
Lemma alias_1053:Store.acc 1053%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3642%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1053%num 3642%num 1(DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.statement_by_index 3(erefl true))T1053). Qed.
Lemma alias_1741:Store.acc 1741%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3639%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1741%num 3639%num 1(DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.statement_by_index 4(erefl true))T1741). Qed.
Lemma alias_1050:Store.acc 1050%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 1049%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1050%num 1049%num 1(DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.statement_by_index 5(erefl true))T1050). Qed.
Lemma alias_7937:Store.acc 7937%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 1050%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 7937%num 1050%num 1(DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.statement_by_index 6(erefl true))T7937). Qed.
Lemma alias_41561:Store.acc 41561%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 7937%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41561%num 7937%num 1(DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.statement_by_index 7(erefl true))T41561). Qed.
Lemma alias_44943:Store.acc 44943%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 41561%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44943%num 41561%num 1(DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.statement_by_index 8(erefl true))T44943). Qed.
Lemma alias_44973:Store.acc 44973%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 45249%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44973%num 45249%num 1(DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.statement_by_index 9(erefl true))T44973). Qed.
Lemma alias_1049:Store.acc 1049%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 1741%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 1049%num (@Eref VarOrder.T (1741%num))(DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.statement_by_index 11(erefl true)).
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)1049%num (@Eref VarOrder.T (1741%num))Node(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value. by rewrite T1741 in Value.
Qed.
Lemma alias_45249:Store.acc 45249%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 44943%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45249%num (@Eref VarOrder.T (44943%num))(DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.statement_by_index 12(erefl true)).
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45249%num (@Eref VarOrder.T (44943%num))Node(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value. by rewrite T44943 in Value.
Qed.
Theorem page_fault_alias:Store.acc 44973%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 41561%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. by rewrite alias_44973 alias_45249 alias_44943 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. Qed.
Theorem clear_route:Store.acc 3643%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->Store.acc 3642%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->Store.acc 41561%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Load Store.
 have L1055:Store.acc 1055%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by rewrite alias_1055 Load.
 have S1053:Store.acc 1053%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by rewrite alias_1053 Store.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3639%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (1055%num)) (@Eref VarOrder.T (1053%num)))(DUTLSUPFRouteBindings.DUTLSUPFRouteBindings.statement_by_index 10(erefl true)).
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3639%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (1055%num)) (@Eref VarOrder.T (1053%num))) Node(erefl true).
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite T1055 T1053 L1055 S1053 in Value.
 have Zero3639:Store.acc 3639%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by exact Value.
 by rewrite alias_41561 alias_7937 alias_1050 alias_1049 alias_1741 Zero3639.
Qed.
End Actual.
Theorem transfer_next_clear choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)(after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2):
 is_zero(Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 41561%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false].
Proof.
 move=> Capture.
 have[Load Store]:=DUTMemoryRequestPipelineSuccessfulNextFault.DUTMemoryRequestPipelineSuccessfulNextFault.successful_capture_next_clear choices p0 p1 older i0 s0 i1 s1 before view Capture.
 have LCarry:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices p1 p2 s0 i1 s1 i2 s2 view after DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.LoadFault.
 have SCarry:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices p1 p2 s0 i1 s1 i2 s2 view after DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.StoreFault.
 apply(clear_route after).
 - by rewrite(alias_3643 after)LCarry Load.
 - by rewrite(alias_3642 after)SCarry Store.
Qed.
Print Assumptions transfer_next_clear.
End DUTLSUPFRoute.
