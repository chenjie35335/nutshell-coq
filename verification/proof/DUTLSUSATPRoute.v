From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTLSUSATPHold DUTMemoryRequestPipelineFrame DUTMemoryRequestPipelineTransition.
Module DUTLSUSATPRoute.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma alias_41544:Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 8010%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41544%num 8010%num 1(DUTLSUSATPBindings.DUTLSUSATPBindings.statement_by_index 242(erefl true))).
 apply DUTLSUSATPBindings.DUTLSUSATPBindings.wire_type;cbn[DUTLSUSATPBindings.DUTLSUSATPBindings.wires List.In];tauto. Qed.
Lemma alias_8010:Store.acc 8010%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8010%num 1297%num 1(DUTLSUSATPBindings.DUTLSUSATPBindings.statement_by_index 243(erefl true))).
 apply DUTLSUSATPBindings.DUTLSUSATPBindings.wire_type;cbn[DUTLSUSATPBindings.DUTLSUSATPBindings.wires List.In];tauto. Qed.
Lemma alias_1297:Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1297%num 2%num 1(DUTLSUSATPBindings.DUTLSUSATPBindings.statement_by_index 244(erefl true))).
 apply DUTLSUSATPBindings.DUTLSUSATPBindings.wire_type;cbn[DUTLSUSATPBindings.DUTLSUSATPBindings.wires List.In];tauto. Qed.
Lemma alias_107:Store.acc 107%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 107%num 2%num 1(DUTLSUSATPBindings.DUTLSUSATPBindings.statement_by_index 245(erefl true))).
 apply DUTLSUSATPBindings.DUTLSUSATPBindings.wire_type;cbn[DUTLSUSATPBindings.DUTLSUSATPBindings.wires List.In];tauto. Qed.
Lemma alias_3603:Store.acc 3603%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3602%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 3603%num 3602%num 64(DUTLSUSATPBindings.DUTLSUSATPBindings.statement_by_index 246(erefl true))).
 apply DUTLSUSATPBindings.DUTLSUSATPBindings.wire_type;cbn[DUTLSUSATPBindings.DUTLSUSATPBindings.wires List.In];tauto. Qed.
Lemma alias_67:Store.acc 67%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 66%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 67%num 66%num 64(DUTLSUSATPBindings.DUTLSUSATPBindings.statement_by_index 247(erefl true))).
 apply DUTLSUSATPBindings.DUTLSUSATPBindings.wire_type;cbn[DUTLSUSATPBindings.DUTLSUSATPBindings.wires List.In];tauto. Qed.
Lemma alias_1755:Store.acc 1755%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8157%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1755%num 8157%num 64(DUTLSUSATPBindings.DUTLSUSATPBindings.statement_by_index 248(erefl true))).
 apply DUTLSUSATPBindings.DUTLSUSATPBindings.wire_type;cbn[DUTLSUSATPBindings.DUTLSUSATPBindings.wires List.In];tauto. Qed.
Lemma alias_8157:Store.acc 8157%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41676%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8157%num 41676%num 64(DUTLSUSATPBindings.DUTLSUSATPBindings.statement_by_index 249(erefl true))).
 apply DUTLSUSATPBindings.DUTLSUSATPBindings.wire_type;cbn[DUTLSUSATPBindings.DUTLSUSATPBindings.wires List.In];tauto. Qed.
Lemma alias_41676:Store.acc 41676%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41867%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41676%num 41867%num 64(DUTLSUSATPBindings.DUTLSUSATPBindings.statement_by_index 250(erefl true))).
 apply DUTLSUSATPBindings.DUTLSUSATPBindings.wire_type;cbn[DUTLSUSATPBindings.DUTLSUSATPBindings.wires List.In];tauto. Qed.
Lemma alias_3602:Store.acc 3602%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 67%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have SourceType:TE.vtyp 67%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 { apply DUTLSUSATPBindings.DUTLSUSATPBindings.wire_type;cbn[DUTLSUSATPBindings.DUTLSUSATPBindings.wires List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3602%num (@Eref VarOrder.T (67%num))(DUTLSUSATPBindings.DUTLSUSATPBindings.statement_by_index 238(erefl true)).
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3602%num (@Eref VarOrder.T (67%num))Node(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 by rewrite SourceType in Value.
Qed.
Lemma alias_66:Store.acc 66%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 1755%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have SourceType:TE.vtyp 1755%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 { apply DUTLSUSATPBindings.DUTLSUSATPBindings.wire_type;cbn[DUTLSUSATPBindings.DUTLSUSATPBindings.wires List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 66%num (@Eref VarOrder.T (1755%num))(DUTLSUSATPBindings.DUTLSUSATPBindings.statement_by_index 239(erefl true)).
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)66%num (@Eref VarOrder.T (1755%num))Node(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 by rewrite SourceType in Value.
Qed.
Theorem reset_same:Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 107%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof. by rewrite alias_41544 alias_8010 alias_1297 alias_107 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. Qed.
Theorem satp_route:Store.acc 3603%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41867%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. by rewrite alias_3603 alias_3602 alias_67 alias_66 alias_1755 alias_8157 alias_41676 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. Qed.
End Actual.
Theorem live_query_lsu_satp_holds choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2):
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1 ->
 is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 Store.acc 3603%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 3603%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> FU Active.
 have QWidth:size(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1.
 { rewrite(DUTMemoryRequestPipelineFrame.DUTMemoryRequestPipelineFrame.current_carry choices p0 p1 older i0 s0 i1 s1 before view DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.Query).
   exact(DUTMemoryRequestPipelineTransition.DUTMemoryRequestPipelineTransition.query_next_width_one before). }
 have QNext:=DUTMemoryRequestPipelineTransition.DUTMemoryRequestPipelineTransition.query_next_state view QWidth.
 have QCarry:=DUTMemoryRequestPipelineFrame.DUTMemoryRequestPipelineFrame.current_carry choices p1 p2 s0 i1 s1 i2 s2 view after DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.Query.
 have ResetOff:is_zero(Store.acc 107%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { case Reset:(is_zero(Store.acc 107%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in QNext;first exact Reset.
   rewrite QCarry QNext in Active. discriminate Active. }
 have SatpNext:=DUTLSUSATPHold.DUTLSUSATPHold.next_satp choices p0 p1 older i0 s0 i1 s1 before view FU.
 rewrite(reset_same view)ResetOff in SatpNext.
 have SatpCarry:=DUTLSUSATPCarry.DUTLSUSATPCarry.current_carry choices p1 p2 s0 i1 s1 i2 s2 view after DUTLSUSATPStateBindings.DUTLSUSATPStateBindings.Satp.
 rewrite(satp_route after)(satp_route view)SatpCarry SatpNext.
 reflexivity.
Qed.
Print Assumptions live_query_lsu_satp_holds.
End DUTLSUSATPRoute.
