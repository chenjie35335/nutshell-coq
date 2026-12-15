From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes ParameterizedRFTransitionCone MscratchWDataMath CSRResultWritebackBindings WBUFiveLaneContract WBUFiveLaneBindings EXWBCheckerTokenStep.
Module CSRResultWriteback.
Definition wires : seq (VarOrder.T*fgtyp) := [::(41692%num,Fuint 64);(8257%num,Fuint 64)].
Definition checked_wires := match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with
 | Some table=>all (fun field=>TE.find field.1 table == Some field.2) wires | None=>false end.
Local Transparent lo_module_0_stmts LoCircuit.LoCircuit.type_env.
Lemma canonical_wires : checked_wires=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.type_env.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Lemma wire_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id typ :
 List.In (id,typ) wires -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=> Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as [table Run].
 have Check:=canonical_wires. unfold checked_wires in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member.
 move/eqP:Found=>Found.
 exact (NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id typ Found).
Qed.

Theorem actual_commit_read {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc 8257%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 42046%num (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have First:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41692%num 42046%num 64
 (CSRResultWritebackBindings.CSRResultWritebackBindings.pending _ ltac:(unfold CSRResultWritebackBindings.CSRResultWritebackBindings.statements;left;reflexivity))
 (wire_type view 41692%num (Fuint 64) ltac:(unfold wires;left;reflexivity)).
 have Second:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8257%num 41692%num 64
 (CSRResultWritebackBindings.CSRResultWritebackBindings.pending _ ltac:(unfold CSRResultWritebackBindings.CSRResultWritebackBindings.statements;right;left;reflexivity))
 (wire_type view 8257%num (Fuint 64) ltac:(unfold wires;right;left;reflexivity)).
 rewrite Second First ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 exact (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ (MscratchWDataMath.MscratchWDataMath.width_42046 view)).
Qed.
Theorem captured_read_to_wb choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 is_zero(Store.acc 8256%num (ActualRegisterLane.ActualRegisterLane.lane_store before))=false ->
 Store.acc 7967%num (ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 3 ->
 Store.acc 8025%num (ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 42046%num (ActualRegisterLane.ActualRegisterLane.lane_store before).
Proof.
 move=> Capture FU.
 have Data:=WBUFiveLaneContract.WBUFiveLaneContract.captured_lane_to_next_wb_data choices p0 p1 older i0 s0 i1 s1 before after WBUFiveLaneBindings.WBUFiveLaneBindings.CsrLane Capture FU.
 change (Store.acc 8025%num (ActualRegisterLane.ActualRegisterLane.lane_store after)=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 8257%num (ActualRegisterLane.ActualRegisterLane.lane_store before))) in Data.
 rewrite Data actual_commit_read.
 exact (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ (MscratchWDataMath.MscratchWDataMath.width_42046 before)).
Qed.
Theorem captured_same_owner choices cycle older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle cycle) older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle cycle.+1) s0 i1 s1) tokens owner :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 is_zero(Store.acc 1297%num (ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 is_zero(Store.acc 8320%num (ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 is_zero(Store.acc 8256%num (ActualRegisterLane.ActualRegisterLane.lane_store before))=false ->
 Store.acc 7967%num (ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 3 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle (ActualRegisterLane.ActualRegisterLane.lane_store before) tokens)=Some owner /\
 Store.acc 8025%num (ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 42046%num (ActualRegisterLane.ActualRegisterLane.lane_store before).
Proof.
 move=> Owner Reset Flush Capture FU. split.
 - cbn [EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]. by rewrite Reset Flush Capture Owner.
 - exact (captured_read_to_wb choices _ _ _ _ _ _ _ before after Capture FU).
Qed.
Print Assumptions actual_commit_read.
Print Assumptions captured_read_to_wb.
Print Assumptions captured_same_owner.
End CSRResultWriteback.
