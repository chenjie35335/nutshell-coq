From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ValueFlowCertificates ValueFlowTypedTargets.
Module QVF:=ValueFlowCertificates.ValueFlowCertificates.
Module QVT:=ValueFlowTypedTargets.ValueFlowTypedTargets.
Definition queue_ready_nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_62049;lo_module_0_stmt_62050;lo_module_0_stmt_62051;lo_module_0_stmt_62052;lo_module_0_stmt_62053;lo_module_0_stmt_62054;lo_module_0_stmt_62055;lo_module_0_stmt_62056;lo_module_0_stmt_63337;lo_module_0_stmt_63338;lo_module_0_stmt_63339;lo_module_0_stmt_63340].
Definition queue_ready_equal_frontier (p0 p1 v0 v1:bool) := [::
 (312%num,(Fuint 2,[::p0;p1]));(314%num,(Fuint 2,[::p0;p1]));
 (2221%num,(Fuint 1,[::v1]));(2223%num,(Fuint 1,[::v0]))].
Definition queue_ready_targets := [::(1331%num,(Fuint 1,[::true]));(1329%num,(Fuint 1,[::true]))].
Lemma queue_ready_equal_certificate p0 p1 v0 v1 :
 all (fun target=>QVT.check_typed_value_target target.1 target.2.1 target.2.2
 (QVF.run_value_flow (queue_ready_equal_frontier p0 p1 v0 v1) queue_ready_nodes)) queue_ready_targets=true.
Proof. destruct p0,p1,v0,v1; vm_compute; reflexivity. Qed.
Theorem queue_ready_equal_from_frontiers choices phase path te store p0 p1 v0 v1 :
 QVF.frontier_facts te store (queue_ready_equal_frontier p0 p1 v0 v1) ->
 List.Forall (QVF.actual_node_equation choices phase path te store) queue_ready_nodes ->
 forall identifier typ word, List.In (identifier,(typ,word)) queue_ready_targets ->
 TE.vtyp identifier te=typ /\ Store.acc identifier store=word.
Proof.
 move=> Frontiers Equations identifier typ word Member.
 apply (QVT.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontiers Equations).
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _
 (queue_ready_equal_certificate p0 p1 v0 v1) Member).
Qed.
Print Assumptions queue_ready_equal_from_frontiers.
