From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ValueFlowCertificates ValueFlowTypedTargets.
From NutProof Require DUTBranchTakenArithmetic DUTBranchResolvedTarget ALUPredictionTypes ReferenceImmediateMuxSemantics.
Module DUTBranchPredictionControl.









Definition nodes:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_17064;lo_module_0_stmt_17065;lo_module_0_stmt_17066;lo_module_0_stmt_17083;lo_module_0_stmt_17084].
Definition front n taken:seq(VarOrder.T*(fgtyp*bits)):=
 [::(41617%num,(Fuint 7,from_nat 7(NutProof.DUTBranchResolvedTarget.DUTBranchResolvedTarget.function_code n)));(45573%num,(Fuint 1,[::taken]))].
Lemma certificate n taken:n<6 ->
 NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 45637%num(Fuint 1)[::true](NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow(front n taken)nodes)&&
 NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 45785%num(Fuint 1)[::~~taken](NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow(front n taken)nodes)=true.
Proof. destruct n as[|[|[|[|[|[|n]]]]]];move=>Bound;try discriminate Bound;destruct taken;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma equations:List.Forall(NutProof.ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))nodes.
Proof. unfold nodes.
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,40)_ _(erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,41)_ _(erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,42)_ _(erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,59)_ _(erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,60)_ _(erefl _)(erefl true))|]. constructor.
Qed.
Theorem actual_control n:n<6 ->
 Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(NutProof.DUTBranchResolvedTarget.DUTBranchResolvedTarget.function_code n) ->
 Store.acc 45637%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\
 Store.acc 45785%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~NutProof.DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.predicate n(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 move=>Bound Function. have Taken:=NutProof.DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.actual_taken view n Bound Function.
 have Front:NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(front n(NutProof.DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.predicate n(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))).
 { unfold front. repeat constructor.
   - exact(NutProof.ALUPredictionTypes.ALUPredictionTypes.frontier_type view 41617%num(Fuint 7)ltac:(cbn[NutProof.ALUPredictionTypes.ALUPredictionTypes.frontier List.In];tauto)).
   - exact Function.
   - exact(NutProof.DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.field view 45573%num(Fuint 1)ltac:(cbn[NutProof.DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.fields List.In];tauto)).
   - exact Taken. }
 have/andP[First Second]:=certificate n(NutProof.DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.predicate n(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))Bound.
 split.
 - exact(proj2(NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase[::] _ _ Front equations First)).
 - exact(proj2(NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase[::] _ _ Front equations Second)).
Qed.
End Actual.
Print Assumptions actual_control.
End DUTBranchPredictionControl.
