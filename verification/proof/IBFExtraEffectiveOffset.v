From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IBFOffsetReachableShape DUTIBFIdleSelection DUTIBFInputTypes ReferenceImmediateMuxSemantics ImmediatePayloadNodeSemantics.
Module IBFExtraEffectiveOffset.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module E:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module C:=LoCircuit.LoCircuit.
Module M:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Lemma raw_source{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 51294%num(A.lane_store view)=from_nat 2 1 ->
 Store.acc 51406%num(A.lane_store view)=C.fit(Fuint 3)(Store.acc 51292%num(A.lane_store view)).
Proof.
 move=>State.
 have[_ Guard]:=P.node_legacy choices phase[::] _ _ 51549%num _
 (M.equation view(75,112)51549%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 51294%num)(@Econst VarOrder.T(Fuint 2)[::false;false]))(erefl _)(erefl true))(erefl true).
 rewrite value_binary P.value_ref P.value_literal in Guard. cbn[LoFirrtl.type_of_fexpr]in Guard.
 rewrite(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view)State in Guard.
 change(Store.acc 51549%num(A.lane_store view)=[::false])in Guard.
 have[ExtractType _]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::] _ _ 51548%num 46566%num 2 0
 (M.equation view(75,113)51548%num(@Eprim_unop VarOrder.T(Uextr 2 0)(@Eref VarOrder.T 46566%num))(erefl _)(erefl true)).
 exact(M.inactive_mux view(75,115)51406%num 51549%num 51548%num 51292%num 3 3(erefl _)(erefl true)ExtractType(DUTIBFInputTypes.DUTIBFInputTypes.field_type view 51292%num(Fuint 3)ltac:(cbn[DUTIBFInputTypes.DUTIBFInputTypes.typed_fields List.In];tauto))(erefl _)(erefl _)ltac:(by rewrite Guard)).
Qed.
Lemma effective_six{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 51294%num(A.lane_store view)=from_nat 2 1 ->
 Store.acc 51292%num(A.lane_store view)=from_nat 3 6 ->
 Store.acc 51406%num(A.lane_store view)=from_nat 3 6.
Proof. move=>State Offset. rewrite(raw_source view State)Offset. reflexivity. Qed.
Theorem actual_offset choices initial whole current records:
 S.execution choices initial whole current records ->
 Store.acc 51294%num(A.lane_store(E.actual choices current))=from_nat 2 1 ->
 Store.acc 51406%num(A.lane_store(E.actual choices current))=from_nat 3 2 ->
 Store.acc 51292%num(A.lane_store(E.actual choices current))=from_nat 3 2.
Proof.
 move=>Execution State Offset.
 have Width:=IBFOffsetReachableShape.IBFOffsetReachableShape.current_size choices initial whole current records Execution.
 have Fitted:C.fit(Fuint 3)(Store.acc 51292%num(A.lane_store(E.actual choices current)))=Store.acc 51292%num(A.lane_store(E.actual choices current)).
 { apply P.fit_at_width. exact Width. }
 rewrite(raw_source(E.actual choices current)State)Fitted in Offset. exact Offset.
Qed.
Print Assumptions actual_offset.
End IBFExtraEffectiveOffset.
