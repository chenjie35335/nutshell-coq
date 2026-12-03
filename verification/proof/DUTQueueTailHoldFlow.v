From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ValueFlowCertificates ValueFlowTypedTargets.
Module QVF:=ValueFlowCertificates.ValueFlowCertificates.
Module QVT:=ValueFlowTypedTargets.ValueFlowTypedTargets.
Definition queue_tail_nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_61825;lo_module_0_stmt_63786;lo_module_0_stmt_63787;lo_module_0_stmt_63788;lo_module_0_stmt_63789;lo_module_0_stmt_63790;lo_module_0_stmt_63791;lo_module_0_stmt_63792;lo_module_0_stmt_63794].
Definition queue_tail_hold_frontier p0 p1 ready0 ready1 f0 f2 f3 := [::
 (312%num,(Fuint 2,[::p0;p1]));(1184%num,(Fuint 1,[::ready1]));
 (1296%num,(Fuint 1,[::ready0]));(1861%num,(Fuint 4,[::f0;false;f2;f3]));
 (1884%num,(Fuint 1,[::false]));(1885%num,(Fuint 1,[::false]))].
Lemma queue_tail_hold_certificate p0 p1 ready0 ready1 f0 f2 f3 :
 QVT.check_typed_value_target (311%num) (Fuint 2) [::p0;p1]
 (QVF.run_value_flow (queue_tail_hold_frontier p0 p1 ready0 ready1 f0 f2 f3) queue_tail_nodes)=true.
Proof.
 destruct p0,p1,ready0,ready1,f0,f2,f3; vm_compute; reflexivity.
Qed.
Theorem queue_tail_hold_from_frontiers choices phase path te store p0 p1 ready0 ready1 f0 f2 f3 :
 QVF.frontier_facts te store (queue_tail_hold_frontier p0 p1 ready0 ready1 f0 f2 f3) ->
 List.Forall (QVF.actual_node_equation choices phase path te store) queue_tail_nodes ->
 TE.vtyp (311%num) te=Fuint 2 /\ Store.acc (311%num) store=[::p0;p1].
Proof.
 move=> Frontiers Equations.
 exact (QVT.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontiers Equations
 (queue_tail_hold_certificate p0 p1 ready0 ready1 f0 f2 f3)).
Qed.
Print Assumptions queue_tail_hold_from_frontiers.
