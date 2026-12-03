From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ValueFlowCertificates ValueFlowTypedTargets DUTQueueTailHoldFlow.
Module QVF:=ValueFlowCertificates.ValueFlowCertificates.
Module QVT:=ValueFlowTypedTargets.ValueFlowTypedTargets.
From NutProof Require Export DUTQueueTailStallCertificate.
Theorem queue_tail_stall_from_frontiers choices phase path te store p0 p1 ready0 ready1 valid0 valid1 f0 f2 f3 :
 (valid0 && ready0)=false -> (valid1 && ready1)=false ->
 QVF.frontier_facts te store (queue_tail_stall_frontier p0 p1 ready0 ready1 valid0 valid1 f0 f2 f3) ->
 List.Forall (QVF.actual_node_equation choices phase path te store) queue_tail_nodes ->
 TE.vtyp (311%num) te=Fuint 2 /\ Store.acc (311%num) store=[::p0;p1].
Proof.
 move=> No0 No1 Frontiers Equations.
 exact (QVT.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontiers Equations
 (queue_tail_stall_certificate p0 p1 ready0 ready1 valid0 valid1 f0 f2 f3 No0 No1)).
Qed.
Print Assumptions queue_tail_stall_from_frontiers.
