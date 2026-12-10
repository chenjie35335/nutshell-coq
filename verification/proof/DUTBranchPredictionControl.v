From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ValueFlowCertificates ValueFlowTypedTargets.
From NutProof Require DUTBranchTakenArithmetic DUTBranchResolvedTarget ALUPredictionTypes ReferenceImmediateMuxSemantics.
Module DUTBranchPredictionControl.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module D:=DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.
Module R:=DUTBranchResolvedTarget.DUTBranchResolvedTarget.
Module B:=ALUPredictionTypes.ALUPredictionTypes.
Module M:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Module F:=ValueFlowCertificates.ValueFlowCertificates.
Module T:=ValueFlowTypedTargets.ValueFlowTypedTargets.
Definition nodes:seq C.stmt:=[::lo_module_0_stmt_17064;lo_module_0_stmt_17065;lo_module_0_stmt_17066;lo_module_0_stmt_17083;lo_module_0_stmt_17084].
Definition front n taken:seq(VarOrder.T*(fgtyp*bits)):=
 [::(41617%num,(Fuint 7,from_nat 7(R.function_code n)));(45573%num,(Fuint 1,[::taken]))].
Lemma certificate n taken:n<6 ->
 T.check_typed_value_target 45637%num(Fuint 1)[::true](F.run_value_flow(front n taken)nodes)&&
 T.check_typed_value_target 45785%num(Fuint 1)[::~~taken](F.run_value_flow(front n taken)nodes)=true.
Proof. destruct n as[|[|[|[|[|[|n]]]]]];move=>Bound;try discriminate Bound;destruct taken;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp F.run_value_flow T.check_typed_value_target.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma equations:List.Forall(F.actual_node_equation choices phase[::](V.view_types view)(A.lane_store view))nodes.
Proof. unfold nodes.
 constructor;[exact(M.equation view(133,40)_ _(erefl _)(erefl true))|].
 constructor;[exact(M.equation view(133,41)_ _(erefl _)(erefl true))|].
 constructor;[exact(M.equation view(133,42)_ _(erefl _)(erefl true))|].
 constructor;[exact(M.equation view(133,59)_ _(erefl _)(erefl true))|].
 constructor;[exact(M.equation view(133,60)_ _(erefl _)(erefl true))|]. constructor.
Qed.
Theorem actual_control n:n<6 ->
 Store.acc 41617%num(A.lane_store view)=from_nat 7(R.function_code n) ->
 Store.acc 45637%num(A.lane_store view)=[::true] /\
 Store.acc 45785%num(A.lane_store view)=[::~~D.predicate n(Store.acc 41619%num(A.lane_store view))(Store.acc 41618%num(A.lane_store view))].
Proof.
 move=>Bound Function. have Taken:=D.actual_taken view n Bound Function.
 have Front:F.frontier_facts(V.view_types view)(A.lane_store view)(front n(D.predicate n(Store.acc 41619%num(A.lane_store view))(Store.acc 41618%num(A.lane_store view)))).
 { unfold front. repeat constructor.
   - exact(B.frontier_type view 41617%num(Fuint 7)ltac:(cbn[B.frontier List.In];tauto)).
   - exact Function.
   - exact(D.field view 45573%num(Fuint 1)ltac:(cbn[D.fields List.In];tauto)).
   - exact Taken. }
 have/andP[First Second]:=certificate n(D.predicate n(Store.acc 41619%num(A.lane_store view))(Store.acc 41618%num(A.lane_store view)))Bound.
 split.
 - exact(proj2(T.checked_typed_value_target_sound _ _ _ _ _ choices phase[::] _ _ Front equations First)).
 - exact(proj2(T.checked_typed_value_target_sound _ _ _ _ _ choices phase[::] _ _ Front equations Second)).
Qed.
End Actual.
Print Assumptions actual_control.
End DUTBranchPredictionControl.
