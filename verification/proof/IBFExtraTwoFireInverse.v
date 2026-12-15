From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ValueFlowCertificates ValueFlowTypedTargets.
From NutProof Require IBFExtraOffsetTwoAdvance.
Module IBFExtraTwoFireInverse.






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
 NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 51293%num(Fuint 2)(Store.acc 51293%num values)result &&
 NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 51291%num(Fuint 3)(Store.acc 51291%num values)result &&
 ~~((Store.acc 51293%num values==from_nat 2 1)&&(Store.acc 51291%num values==from_nat 3 2))
 |None=>false end.
Lemma certificate which o0 o1 o2 e0 e1 e2 b0 b1 b2 b3:
 excludes_pair(NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier which o0 o1 o2 e0 e1 e2 b0 b1 b2 b3)NutProof.IBFExtraOffsetTwoAdvance.IBFExtraOffsetTwoAdvance.nodes)=true.
Proof.
 destruct which.
 - destruct o0,o1,o2,e0,e1,e2,b0,b1,b2,b3;vm_compute;reflexivity.
 - destruct o0,o1,o2,b0,b1,b2,b3;vm_compute;reflexivity.
 - destruct o0,o1,o2,e0,e1,e2,b0,b1,b2,b3;vm_compute;reflexivity.
Qed.
Local Opaque NutCoreModel.lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target.
Lemma excludes_sound fields nodes choices phase path actual_types actual_store:
 NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts actual_types actual_store fields ->
 List.Forall(NutProof.ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path actual_types actual_store)nodes ->
 excludes_pair(NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow fields nodes)=true ->
 ~(Store.acc 51293%num actual_store=from_nat 2 1 /\ Store.acc 51291%num actual_store=from_nat 3 2).
Proof.
 move=>Front Equations Check[State Offset].
 case Run:(NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow fields nodes)=>[[table values]|]in Check;last discriminate Check.
 move/andP:Check=>[/andP[StateCheck OffsetCheck]Different].
 have[_ StateValue]:=NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound fields nodes 51293%num(Fuint 2)(Store.acc 51293%num values)choices phase path actual_types actual_store Front Equations ltac:(by rewrite Run).
 have[_ OffsetValue]:=NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound fields nodes 51291%num(Fuint 3)(Store.acc 51291%num values)choices phase path actual_types actual_store Front Equations ltac:(by rewrite Run).
 rewrite -StateValue -OffsetValue State Offset !eqxx in Different. discriminate Different.
Qed.
Theorem actual_excludes{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)which o0 o1 o2 e0 e1 e2 b0 b1 b2 b3:
 NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier which o0 o1 o2 e0 e1 e2 b0 b1 b2 b3) ->
 ~(Store.acc 51293%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 1 /\Store.acc 51291%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 2).
Proof.
 move=>Front. exact(excludes_sound _ _ choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)Front(NutProof.IBFExtraOffsetTwoAdvance.IBFExtraOffsetTwoAdvance.equations view)(certificate which o0 o1 o2 e0 e1 e2 b0 b1 b2 b3)).
Qed.
Print Assumptions actual_excludes.
End IBFExtraTwoFireInverse.
