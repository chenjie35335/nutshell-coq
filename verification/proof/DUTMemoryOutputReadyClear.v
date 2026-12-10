From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMemoryOutputReadyClearBindings DUTMemoryArbiterHandshake.
Module DUTMemoryOutputReadyClear.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac typ:=apply DUTMemoryOutputReadyClearBindings.DUTMemoryOutputReadyClearBindings.wire_type;cbn[DUTMemoryOutputReadyClearBindings.DUTMemoryOutputReadyClearBindings.wires List.In];tauto.
Let T92:TE.vtyp 92%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T3589:TE.vtyp 3589%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T3714:TE.vtyp 3714%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T3595:TE.vtyp 3595%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T3554:TE.vtyp 3554%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let N3588:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3588%num ((@Emux VarOrder.T (@Eref VarOrder.T (3707%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (92%num))))(DUTMemoryOutputReadyClearBindings.DUTMemoryOutputReadyClearBindings.statement_by_index 0(erefl true)).
Let N3725:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3725%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3589%num)) (@Eref VarOrder.T (3714%num))))(DUTMemoryOutputReadyClearBindings.DUTMemoryOutputReadyClearBindings.statement_by_index 4(erefl true)).
Theorem ready_clears_output:
 Store.acc 92%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->Store.acc 3554%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 3725%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=> Ready Buffer.
 have[_ Gate]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3588%num _ N3588(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Gate. cbn[LoFirrtl.type_of_fexpr]in Gate.
 rewrite T92 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Ready in Gate.
 have One3588:Store.acc 3588%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { case Selected:(is_zero(Store.acc 3707%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Gate;exact Gate. }
 have A3589:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 3589%num 3588%num 1(DUTMemoryOutputReadyClearBindings.DUTMemoryOutputReadyClearBindings.statement_by_index 1(erefl true))T3589.
 have A3595:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 3595%num 3554%num 1(DUTMemoryOutputReadyClearBindings.DUTMemoryOutputReadyClearBindings.statement_by_index 2(erefl true))T3595.
 have A3714:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 3714%num 3595%num 1(DUTMemoryOutputReadyClearBindings.DUTMemoryOutputReadyClearBindings.statement_by_index 3(erefl true))T3714.
 have One3589:Store.acc 3589%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]by rewrite A3589 One3588.
 have One3714:Store.acc 3714%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]by rewrite A3714 A3595 Buffer.
 have[_ Clear]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 3725%num 3589%num 3714%num T3589 T3714 N3725.
 rewrite One3589 One3714 in Clear. exact Clear.
Qed.
End Actual.
Print Assumptions ready_clears_output.
End DUTMemoryOutputReadyClear.
