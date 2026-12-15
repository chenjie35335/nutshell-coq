From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ReferenceAddPathTypeMembers ValueFlowCertificates ValueFlowTypedTargets.
From NutProof Require ReferenceImmediateMuxSemantics IBFCarryPCOwnerHistory DUTIBFStateBindings IBFCarryPCBindings.
Module IBFOffsetEvenControl.








Definition nodes:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_9755;lo_module_0_stmt_9756;lo_module_0_stmt_9757;lo_module_0_stmt_9758;lo_module_0_stmt_9759;lo_module_0_stmt_9760;lo_module_0_stmt_9761;lo_module_0_stmt_9762;lo_module_0_stmt_9763;lo_module_0_stmt_9764;lo_module_0_stmt_9765;lo_module_0_stmt_9766;lo_module_0_stmt_9767;lo_module_0_stmt_9768;lo_module_0_stmt_9769;lo_module_0_stmt_9770;lo_module_0_stmt_9771;lo_module_0_stmt_9772;lo_module_0_stmt_9842;lo_module_0_stmt_9843;lo_module_0_stmt_9844;lo_module_0_stmt_9845;lo_module_0_stmt_9847;lo_module_0_stmt_9885;lo_module_0_stmt_9886;lo_module_0_stmt_9887;lo_module_0_stmt_9888;lo_module_0_stmt_9890].
Definition positions:seq nat:=[::9755;9756;9757;9758;9759;9760;9761;9762;9763;9764;9765;9766;9767;9768;9769;9770;9771;9772;9842;9843;9844;9845;9847;9885;9886;9887;9888;9890].
Definition source_at position:=reference_type_position_statement(Nat.div position 128,Nat.modulo position 128).
Lemma rows:nodes=map source_at positions. Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid:all(fun p=>ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position(Nat.div p 128,Nat.modulo p 128))positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma are_nodes:all(fun st=>match st with Snode _ _=>true|_=>false end)nodes=true.
Proof. reflexivity. Qed.
Definition frontier(e0 e1 e2 r b0 b1 b2 b3 f0 f1 o1 o2:bool):=[::
 (51406%num,(Fuint 3,[::e0;e1;e2]));(51324%num,(Fuint 1,[::r]));(46500%num,(Fuint 4,[::b0;b1;b2;b3]));
 (51440%num,(Fuint 1,[::f0]));(51408%num,(Fuint 1,[::f1]));(51292%num,(Fuint 3,[::false;o1;o2]))].
Definition check result:=match result with Some(_,values)=>
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 51353%num(Fuint 3)(Store.acc 51353%num values)result &&
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 51368%num(Fuint 3)(Store.acc 51368%num values)result &&
 ~~lsb(Store.acc 51353%num values)&& ~~lsb(Store.acc 51368%num values)
 |None=>false end.
Lemma certificate e0 e1 e2 r b0 b1 b2 b3 f0 f1 o1 o2:
 check(ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier e0 e1 e2 r b0 b1 b2 b3 f0 f1 o1 o2)nodes)=true.
Proof. destruct e0,e1,e2,r,b0,b1,f0,f1,o1,o2;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp ValueFlowCertificates.ValueFlowCertificates.run_value_flow ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma equations:List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))nodes.
Proof.
 apply List.Forall_forall. move=>st Member.
 have Node:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ are_nodes Member.
 rewrite rows in Member. apply List.in_map_iff in Member as[p[Same Member]].
 have Valid:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ positions_valid Member.
 destruct st;try discriminate.
 exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(Nat.div p 128,Nat.modulo p 128)_ _ Same Valid).
Qed.
Theorem actual_even e0 e1 e2 r b0 b1 b2 b3 f0 f1 o1 o2:
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier e0 e1 e2 r b0 b1 b2 b3 f0 f1 o1 o2) ->
 lsb(Store.acc 51353%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\lsb(Store.acc 51368%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Front. have Cert:=certificate e0 e1 e2 r b0 b1 b2 b3 f0 f1 o1 o2.
 case Run:(ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier e0 e1 e2 r b0 b1 b2 b3 f0 f1 o1 o2)nodes)=>[[table values]|]in Cert;last discriminate Cert.
 have/andP[/andP[/andP[T0 T1]E0]E1]:=Cert.
 have V0:=proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ 51353%num(Fuint 3)(Store.acc 51353%num values)choices phase[::]_ _ Front equations ltac:(by rewrite Run)).
 have V1:=proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ 51368%num(Fuint 3)(Store.acc 51368%num values)choices phase[::]_ _ Front equations ltac:(by rewrite Run)).
 rewrite V0 V1. exact(conj(negbTE E0)(negbTE E1)).
Qed.
End Actual.
Print Assumptions actual_even.
End IBFOffsetEvenControl.
