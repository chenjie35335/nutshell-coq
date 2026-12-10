From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ActualFlatEdgeView ActualRegisterLane NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes ParameterizedRFTransitionCone MDUResultWritebackBindings WBUFiveLaneContract WBUFiveLaneBindings EXWBCheckerTokenStep.
Module MDUResultWriteback.
Definition checked_port := match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with
 | Some table=>TE.find 8258%num table == Some(Fuint 64) | None=>false end.
Lemma canonical_port : checked_port=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Theorem actual_commit_result {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 8258%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41693%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as [table Run].
 have Check:=canonical_port. unfold checked_port in Check. rewrite Run in Check.
 move/eqP:Check=>Found.
 have Typ:=NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run 8258%num(Fuint 64)Found.
 exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8258%num 41693%num 64
 (MDUResultWritebackBindings.MDUResultWritebackBindings.pending _ ltac:(unfold MDUResultWritebackBindings.MDUResultWritebackBindings.statements;left;reflexivity))Typ).
Qed.
Theorem captured_result_to_wb choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=false ->
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 2 ->
 Store.acc 8025%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41693%num(ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 move=>Capture FU.
 have Data:=WBUFiveLaneContract.WBUFiveLaneContract.captured_lane_to_next_wb_data choices p0 p1 older i0 s0 i1 s1 before after WBUFiveLaneBindings.WBUFiveLaneBindings.MduLane Capture FU.
 change(Store.acc 8025%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8258%num(ActualRegisterLane.ActualRegisterLane.lane_store before)))in Data.
 by rewrite Data actual_commit_result ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem captured_same_owner choices cycle older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)s0 i1 s1)tokens owner:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 is_zero(Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=false ->
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 2 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner /\
 Store.acc 8025%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41693%num(ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 move=>Owner Reset Flush Capture FU. split.
 - cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]. by rewrite Reset Flush Capture Owner.
 - exact(captured_result_to_wb choices _ _ _ _ _ _ _ before after Capture FU).
Qed.
Print Assumptions actual_commit_result.
Print Assumptions captured_result_to_wb.
Print Assumptions captured_same_owner.
End MDUResultWriteback.
