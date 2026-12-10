From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ReferenceAddPathTypeMembers ValueFlowCertificates ValueFlowTypedTargets.
From NutProof Require ReferenceImmediateMuxSemantics IBFCarryPCOwnerHistory DUTIBFStateBindings IBFCarryPCBindings.
Module FrontendBufferReadyControl.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module M:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Module O:=IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.
Module S:=DUTIBFStateBindings.DUTIBFStateBindings.
Module B:=IBFCarryPCBindings.IBFCarryPCBindings.
Definition nodes:seq C.stmt:=[::lo_module_0_stmt_11645;lo_module_0_stmt_11646;lo_module_0_stmt_11648;lo_module_0_stmt_11649].
Definition positions:seq nat:=[::11645;11646;11648;11649].
Definition source_at position:=reference_type_position_statement(Nat.div position 128,Nat.modulo position 128).
Lemma rows:nodes=map source_at positions. Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid:all(fun p=>ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position(Nat.div p 128,Nat.modulo p 128))positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma are_nodes:all(fun st=>match st with Snode _ _=>true|_=>false end)nodes=true.
Proof. reflexivity. Qed.
Definition frontier (old down gate:bool) := [::(48391%num,(Fuint 1,[::old]));(48351%num,(Fuint 1,[::down]));(48505%num,(Fuint 1,[::old]));(49977%num,(Fuint 1,[::gate]))].
Lemma certificate old down gate:
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 49926%num (Fuint 1) [:: ~~old || (down && old && gate)]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier old down gate)nodes)=true.
Proof. destruct old,down,gate;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp ValueFlowCertificates.ValueFlowCertificates.run_value_flow ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma equations:List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](V.view_types view)(A.lane_store view))nodes.
Proof.
 apply List.Forall_forall. move=>st Member.
 have Node:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ are_nodes Member.
 rewrite rows in Member. apply List.in_map_iff in Member as[p[Same Member]].
 have Valid:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ positions_valid Member.
 destruct st;try discriminate.
 exact(M.equation view(Nat.div p 128,Nat.modulo p 128)_ _ Same Valid).
Qed.
Theorem actual_value old down gate:
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts(V.view_types view)(A.lane_store view)(frontier old down gate) ->
 Store.acc 49926%num(A.lane_store view)=[:: ~~old || (down && old && gate)].
Proof.
 move=>Front. exact(proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ 49926%num(Fuint 1)_ choices phase[::]_ _ Front equations(certificate old down gate))).
Qed.
End Actual.
Print Assumptions actual_value.
End FrontendBufferReadyControl.
