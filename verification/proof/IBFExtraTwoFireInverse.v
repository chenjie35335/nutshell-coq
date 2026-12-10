From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ValueFlowCertificates ValueFlowTypedTargets.
From NutProof Require IBFExtraOffsetTwoAdvance.
Module IBFExtraTwoFireInverse.
Module G:=IBFExtraOffsetTwoAdvance.IBFExtraOffsetTwoAdvance.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module VF:=ValueFlowCertificates.ValueFlowCertificates.
Module VT:=ValueFlowTypedTargets.ValueFlowTypedTargets.
Inductive producer:=Idle|Extra|Wait3.
Definition code which:=match which with Idle=>0|Extra=>1|Wait3=>3 end.
Definition frontier which o0 o1 o2 e0 e1 e2 b0 b1 b2 b3:=[::
 (51294%num,(Fuint 2,from_nat 2(code which)));
 (51292%num,(Fuint 3,[::o0;o1;o2]));
 (51406%num,(Fuint 3,if which is Extra then[::o0;o1;o2]else[::e0;e1;e2]));
 (51324%num,(Fuint 1,[::false]));(46500%num,(Fuint 4,[::b0;b1;b2;b3]));
 (46570%num,(Fuint 1,[::true]));(46226%num,(Fuint 1,[::true]));
 (46490%num,(Fuint 1,[::true]));(46488%num,(Fuint 1,[::false]))].
Definition excludes_pair result:=match result with
 |Some(table,values)=>
 VT.check_typed_value_target 51293%num(Fuint 2)(Store.acc 51293%num values)result &&
 VT.check_typed_value_target 51291%num(Fuint 3)(Store.acc 51291%num values)result &&
 ~~((Store.acc 51293%num values==from_nat 2 1)&&(Store.acc 51291%num values==from_nat 3 2))
 |None=>false end.
Lemma certificate which o0 o1 o2 e0 e1 e2 b0 b1 b2 b3:
 excludes_pair(VF.run_value_flow(frontier which o0 o1 o2 e0 e1 e2 b0 b1 b2 b3)G.nodes)=true.
Proof.
 destruct which.
 - destruct o0,o1,o2,e0,e1,e2,b0,b1,b2,b3;vm_compute;reflexivity.
 - destruct o0,o1,o2,b0,b1,b2,b3;vm_compute;reflexivity.
 - destruct o0,o1,o2,e0,e1,e2,b0,b1,b2,b3;vm_compute;reflexivity.
Qed.
Local Opaque NutCoreModel.lo_module_0_stmts C.pending VF.run_value_flow VT.check_typed_value_target.
Lemma excludes_sound fields nodes choices phase path actual_types actual_store:
 VF.frontier_facts actual_types actual_store fields ->
 List.Forall(VF.actual_node_equation choices phase path actual_types actual_store)nodes ->
 excludes_pair(VF.run_value_flow fields nodes)=true ->
 ~(Store.acc 51293%num actual_store=from_nat 2 1 /\ Store.acc 51291%num actual_store=from_nat 3 2).
Proof.
 move=>Front Equations Check[State Offset].
 case Run:(VF.run_value_flow fields nodes)=>[[table values]|]in Check;last discriminate Check.
 move/andP:Check=>[/andP[StateCheck OffsetCheck]Different].
 have[_ StateValue]:=VT.checked_typed_value_target_sound fields nodes 51293%num(Fuint 2)(Store.acc 51293%num values)choices phase path actual_types actual_store Front Equations ltac:(by rewrite Run).
 have[_ OffsetValue]:=VT.checked_typed_value_target_sound fields nodes 51291%num(Fuint 3)(Store.acc 51291%num values)choices phase path actual_types actual_store Front Equations ltac:(by rewrite Run).
 rewrite -StateValue -OffsetValue State Offset !eqxx in Different. discriminate Different.
Qed.
Theorem actual_excludes{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)which o0 o1 o2 e0 e1 e2 b0 b1 b2 b3:
 VF.frontier_facts(V.view_types view)(A.lane_store view)(frontier which o0 o1 o2 e0 e1 e2 b0 b1 b2 b3) ->
 ~(Store.acc 51293%num(A.lane_store view)=from_nat 2 1 /\Store.acc 51291%num(A.lane_store view)=from_nat 3 2).
Proof.
 move=>Front. exact(excludes_sound _ _ choices phase[::](V.view_types view)(A.lane_store view)Front(G.equations view)(certificate which o0 o1 o2 e0 e1 e2 b0 b1 b2 b3)).
Qed.
Print Assumptions actual_excludes.
End IBFExtraTwoFireInverse.
