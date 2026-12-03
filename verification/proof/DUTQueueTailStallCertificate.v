From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ValueFlowCertificates ValueFlowTypedTargets DUTQueueTailHoldFlow.
Module QVF:=ValueFlowCertificates.ValueFlowCertificates.
Module QVT:=ValueFlowTypedTargets.ValueFlowTypedTargets.
Definition queue_tail_stall_frontier p0 p1 ready0 ready1 valid0 valid1 f0 f2 f3 := [::
 (312%num,(Fuint 2,[::p0;p1]));(1184%num,(Fuint 1,[::ready1]));
 (1296%num,(Fuint 1,[::ready0]));(1861%num,(Fuint 4,[::f0;false;f2;f3]));
 (1884%num,(Fuint 1,[::valid1]));(1885%num,(Fuint 1,[::valid0]))].
Lemma queue_tail_stall_certificate p0 p1 ready0 ready1 valid0 valid1 f0 f2 f3 :
 (valid0 && ready0)=false -> (valid1 && ready1)=false ->
 QVT.check_typed_value_target (311%num) (Fuint 2) [::p0;p1]
 (QVF.run_value_flow (queue_tail_stall_frontier p0 p1 ready0 ready1 valid0 valid1 f0 f2 f3) queue_tail_nodes)=true.
Proof.
 destruct valid0,ready0,valid1,ready1; intros No0 No1; try discriminate;
 destruct p0,p1,f0,f2,f3; vm_compute; reflexivity.
Qed.
Print Assumptions queue_tail_stall_certificate.
