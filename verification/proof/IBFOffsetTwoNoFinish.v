From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ReferenceAddPathTypeMembers ValueFlowCertificates ValueFlowTypedTargets.
From NutProof Require DUTIBFAlignedWords DUTIBFControlFields IBFIdleOddNoValid ReferenceImmediateMuxSemantics IBFCarryPCOwnerHistory DUTIBFStateBindings IBFCarryPCBindings.
Module IBFOffsetTwoNoFinish.








Definition nodes:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_9736;lo_module_0_stmt_9737;lo_module_0_stmt_9738;lo_module_0_stmt_9739;lo_module_0_stmt_9740;lo_module_0_stmt_9741;lo_module_0_stmt_9742;lo_module_0_stmt_9743;lo_module_0_stmt_9744;lo_module_0_stmt_9745;lo_module_0_stmt_9746;lo_module_0_stmt_9747;lo_module_0_stmt_9748;lo_module_0_stmt_9749;lo_module_0_stmt_9750;lo_module_0_stmt_9751;lo_module_0_stmt_9752;lo_module_0_stmt_9753;lo_module_0_stmt_9754].
Definition positions:seq nat:=[::9736;9737;9738;9739;9740;9741;9742;9743;9744;9745;9746;9747;9748;9749;9750;9751;9752;9753;9754].
Definition source_at position:=reference_type_position_statement(Nat.div position 128,Nat.modulo position 128).
Lemma rows:nodes=map source_at positions. Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid:all(fun p=>ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position(Nat.div p 128,Nat.modulo p 128))positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma are_nodes:all(fun st=>match st with Snode _ _=>true|_=>false end)nodes=true.
Proof. reflexivity. Qed.
Definition frontier(b0 b2 b3:bool):=[::(51406%num,(Fuint 3,from_nat 3 2));(51324%num,(Fuint 1,[::false]));(46500%num,(Fuint 4,[::b0;false;b2;b3]))].
Lemma certificate b0 b2 b3:
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 51410%num(Fuint 1)[::false]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier b0 b2 b3)nodes)=true.
Proof. destruct b0,b2,b3;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp ValueFlowCertificates.ValueFlowCertificates.run_value_flow ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma equations:List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))nodes.
Proof.
 apply List.Forall_forall. move=>st Member.
 have Node:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ are_nodes Member.
 rewrite rows in Member. apply List.in_map_iff in Member as[p[Same Member]].
 have Valid:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ positions_valid Member.
 destruct st;try discriminate.
 exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(Nat.div p 128,Nat.modulo p 128)_ _ Same Valid).
Qed.
Theorem actual_no_finish:
 Store.acc 51406%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 2 ->
 Store.acc 51324%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 nth false(Store.acc 46500%num(ActualRegisterLane.ActualRegisterLane.lane_store view))1=false ->
 Store.acc 51410%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Offset Ordinary Branch.
 have Input:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46500%num 46499%num 4
 ltac:(eapply DUTIBFControlFields.DUTIBFControlFields.connection_pending;cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)
 ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have Width:size(Store.acc 46500%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 4 by rewrite Input ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[b0[b1[b2[b3 Word]]]]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_four _ Width.
 rewrite Word /= in Branch. subst b1.
 have[OT _]:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,7)51324%num(@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 51527%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))Logic.eq_refl Logic.eq_refl.
 change(TE.vtyp 51324%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in OT.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier b0 b2 b3).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,frontier.
   constructor;first exact(conj(DUTIBFAlignedWords.DUTIBFAlignedWords.field_type view 51406%num(Fuint 3)ltac:(cbn[DUTIBFAlignedWords.DUTIBFAlignedWords.fields List.In];tauto))Offset).
   constructor;first exact(conj OT Ordinary).
   constructor;first exact(conj(DUTIBFControlFields.DUTIBFControlFields.field_type view 46500%num(Fuint 4)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))Word). constructor. }
 exact(proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ 51410%num(Fuint 1)[::false]choices phase[::]_ _ Front equations(certificate b0 b2 b3))).
Qed.
End Actual.
Print Assumptions actual_no_finish.
End IBFOffsetTwoNoFinish.
