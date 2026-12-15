From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ReferenceAddPathTypeMembers ValueFlowCertificates ValueFlowTypedTargets.
From NutProof Require ReferenceImmediateMuxSemantics IBFCarryPCOwnerHistory DUTIBFStateBindings IBFCarryPCBindings.
Module IBFWait2ProducerGuardInverse.








Definition nodes:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_9773;lo_module_0_stmt_9774;lo_module_0_stmt_9775;lo_module_0_stmt_9776;lo_module_0_stmt_9777;lo_module_0_stmt_9778;lo_module_0_stmt_9779;lo_module_0_stmt_9780;lo_module_0_stmt_9781;lo_module_0_stmt_9782;lo_module_0_stmt_9783;lo_module_0_stmt_9828;lo_module_0_stmt_9829;lo_module_0_stmt_9848;lo_module_0_stmt_9851;lo_module_0_stmt_9866;lo_module_0_stmt_9891;lo_module_0_stmt_9897].
Definition positions:seq nat:=[::9773;9774;9775;9776;9777;9778;9779;9780;9781;9782;9783;9828;9829;9848;9851;9866;9891;9897].
Definition source_at position:=reference_type_position_statement(Nat.div position 128,Nat.modulo position 128).
Lemma rows:nodes=map source_at positions. Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid:all(fun p=>ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position(Nat.div p 128,Nat.modulo p 128))positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma are_nodes:all(fun st=>match st with Snode _ _=>true|_=>false end)nodes=true.
Proof. reflexivity. Qed.
Definition frontier s0 s1 e0 e1 e2 r b0 b1 b2 b3:=[::
 (51294%num,(Fuint 2,[::s0;s1]));(51406%num,(Fuint 3,[::e0;e1;e2]));
 (51324%num,(Fuint 1,[::r]));(46500%num,(Fuint 4,[::b0;b1;b2;b3]));
 (46570%num,(Fuint 1,[::true]));(46488%num,(Fuint 1,[::false]))].
Definition gates:seq VarOrder.T:=[::51334%num;51345%num;51363%num;51391%num;51397%num;51419%num;51424%num].
Definition allowed s1 e0 e1 e2 r:= ~~s1&&([::e0;e1;e2]==from_nat 3 6)&& ~~r.
Definition excluded result:=match result with
 |Some(table,values)=>all(fun id=>ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target id(Fuint 1)(Store.acc id values)result)gates && ~~NutProof.IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite values
 |None=>false end.
Lemma certificate s0 s1 e0 e1 e2 r b0 b1 b2 b3:
 allowed s1 e0 e1 e2 r ||excluded(ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier s0 s1 e0 e1 e2 r b0 b1 b2 b3)nodes)=true.
Proof. destruct s0,s1,e0,e1,e2,r,b2;vm_compute;reflexivity. Qed.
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
Theorem actual_allowed s0 s1 e0 e1 e2 r b0 b1 b2 b3:
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier s0 s1 e0 e1 e2 r b0 b1 b2 b3) ->
 NutProof.IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=true ->allowed s1 e0 e1 e2 r=true.
Proof.
 move=>Front Write. have/orP[Good|Bad]:=certificate s0 s1 e0 e1 e2 r b0 b1 b2 b3;first exact Good.
 case Run:(ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier s0 s1 e0 e1 e2 r b0 b1 b2 b3)nodes)=>[[table values]|]in Bad;last discriminate Bad.
 have/andP[Checks NoWrite]:=Bad.
 have Value:forall id,List.In id gates ->Store.acc id(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc id values.
 { move=>id Member.
   have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Checks Member.
   exact(proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ id(Fuint 1)(Store.acc id values)choices phase[::]_ _ Front equations ltac:(by rewrite Run))). }
 unfold NutProof.IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite in Write,NoWrite.
 rewrite (Value 51334%num ltac:(cbn[gates List.In];tauto))(Value 51345%num ltac:(cbn[gates List.In];tauto))(Value 51363%num ltac:(cbn[gates List.In];tauto))(Value 51391%num ltac:(cbn[gates List.In];tauto))(Value 51397%num ltac:(cbn[gates List.In];tauto))(Value 51419%num ltac:(cbn[gates List.In];tauto))(Value 51424%num ltac:(cbn[gates List.In];tauto))in Write.
 rewrite Write in NoWrite. discriminate NoWrite.
Qed.
End Actual.
Print Assumptions actual_allowed.
End IBFWait2ProducerGuardInverse.
