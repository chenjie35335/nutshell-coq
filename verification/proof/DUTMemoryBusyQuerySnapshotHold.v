From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMemoryRequestPipelineQueryReadyBindings DUTMemoryRequestPipelineQueryReadyTypes BooleanNodeZero DUTLSExecMisaligned ActualRegisterLane ParameterizedRFTransitionCone DUTMemoryRequestPipelineControl.
From NutProof Require DUTMemoryRequestPipelineSnapshotStep DUTLSUWaitingReportHold DUTMemoryRequestPipelineHitCongruence DUTMemoryRequestPipelineSnapshotAliasBindings.
Module DUTMemoryBusyQuerySnapshotHold.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let T3713:TE.vtyp 3713%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.wire_type;cbn[DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.wires List.In];tauto. Qed.
Let T106:TE.vtyp 106%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.wire_type;cbn[DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.wires List.In];tauto. Qed.
Let T3745:TE.vtyp 3745%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(DUTMemoryRequestPipelineQueryReadyTypes.DUTMemoryRequestPipelineQueryReadyTypes.node_type_1 _ _ _ _ _ view 3745%num(OriginalX0Assertion.nth_list_member _ 0%num DUTMemoryRequestPipelineQueryReadyTypes.DUTMemoryRequestPipelineQueryReadyTypes.targets_1 14(erefl true))). Qed.
Let N3741:= ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3741%num (@Eref VarOrder.T (3745%num))(DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.statement_by_index 15(erefl true)).
Let N3745:= ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3745%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (106%num)) (@Eref VarOrder.T (3713%num)))(DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.statement_by_index 14(erefl true)).
Let N3726:= ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3726%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (106%num)) (@Eref VarOrder.T (3713%num)))(DUTMemoryRequestPipelineQueryReadyBindings.DUTMemoryRequestPipelineQueryReadyBindings.statement_by_index 16(erefl true)).

Theorem no_request_blocks_snapshots:
 is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 3741%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\ Store.acc 3726%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Request.
 have Input:Store.acc 106%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { rewrite(DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.alias_106 view)(DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.fit_one_zero _ Request). reflexivity. }
 split.
 - have Zero3745:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3745%num 106%num 3713%num T106 T3713(or_introl Input)N3745.
   have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3741%num(@Eref VarOrder.T 3745%num)N3741(erefl true).
   rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
   by rewrite T3745 Zero3745 in Value.
 - exact(BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3726%num 106%num 3713%num T106 T3713(or_introl Input)N3726).
Qed.
End Actual.
Theorem busy_preserves_snapshots choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2):
 is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 forall l,Store.acc(DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.reg l)(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc(DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.reg l)(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> Busy l.
 have Request:=DUTLSUWaitingReportHold.DUTLSUWaitingReportHold.waiting_no_request view Busy.
 have[Entries Address]:=no_request_blocks_snapshots view Request.
 apply(DUTMemoryRequestPipelineSnapshotStep.DUTMemoryRequestPipelineSnapshotStep.current_hold choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 before view after l).
 destruct l;first exact Address;exact Entries.
Qed.
Theorem busy_same_query_satp_hit_holds choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2):
 is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 3603%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 3603%num(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> Busy Query Satp.
 have Snapshot:=busy_preserves_snapshots choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 before view after Busy.
 have QueryAlias:Store.acc 3622%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 3622%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
 { by rewrite(DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.alias_3622 after)(DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.alias_3622 view)Query. }
 have AliasHold l:Store.acc(DUTMemoryRequestPipelineSnapshotAliasBindings.DUTMemoryRequestPipelineSnapshotAliasBindings.port l)(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc(DUTMemoryRequestPipelineSnapshotAliasBindings.DUTMemoryRequestPipelineSnapshotAliasBindings.port l)(ActualRegisterLane.ActualRegisterLane.lane_store view).
 { by rewrite(DUTMemoryRequestPipelineSnapshotAliasBindings.DUTMemoryRequestPipelineSnapshotAliasBindings.actual_alias after l)(DUTMemoryRequestPipelineSnapshotAliasBindings.DUTMemoryRequestPipelineSnapshotAliasBindings.actual_alias view l)(Snapshot l). }
 exact(DUTMemoryRequestPipelineHitCongruence.DUTMemoryRequestPipelineHitCongruence.hit_same_snapshot after view QueryAlias Satp(AliasHold DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.Address)(AliasHold DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.Entry3)(AliasHold DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.Entry2)(AliasHold DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.Entry1)(AliasHold DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.Entry0)).
Qed.
Print Assumptions no_request_blocks_snapshots.
Print Assumptions busy_preserves_snapshots.
Print Assumptions busy_same_query_satp_hit_holds.
End DUTMemoryBusyQuerySnapshotHold.
