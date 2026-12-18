From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import ForwardNodes RFPortJointEntry CSRPortPCQueuePorts.
Module CSRPortPCQueueIssue.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 CSRPortPCQueuePorts.CSRPortPCQueuePorts.
Lemma left:chain S.table S.base regs 1 8543%num 1296%num [::93925].
Proof. vm_compute;reflexivity. Qed.
Lemma good:chain S.table S.base regs 1 8979%num 81223%num [::16833].
Proof. vm_compute;reflexivity. Qed.
Lemma right:chain S.table S.base regs 1 8431%num 8430%num [::94037].
Proof. vm_compute;reflexivity. Qed.
Lemma ty:all (fun i=>check_wire S.table S.base i 1) [::8979%num;8430%num;8431%num;8543%num].
Proof. vm_compute;reflexivity. Qed.
Lemma m16748:check_node dictionary lo_module_0_stmt_16748.
Proof. vm_compute;reflexivity. Qed.
Lemma m16746:check_node dictionary lo_module_0_stmt_16746.
Proof. vm_compute;reflexivity. Qed.
Lemma m16747:check_node dictionary lo_module_0_stmt_16747.
Proof. vm_compute;reflexivity. Qed.
Lemma m16517:check_node dictionary lo_module_0_stmt_16517.
Proof. vm_compute;reflexivity. Qed.
Lemma m16518:check_node dictionary lo_module_0_stmt_16518.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary.
Section Edge.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma live:is_zero (Store.acc 8924%num s)=false -> is_zero (Store.acc 8543%num s)=false.
Proof.
 have [_ A]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ RFJointEntry.m93370)) Logic.eq_refl.
 have [_ B]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m16518)) Logic.eq_refl.
 have [_ D]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m16517)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in A. rewrite LoExpressionFacts.value_binary !value_ref in B. rewrite LoExpressionFacts.value_binary !value_ref in D.
 rewrite A (path_value snap _ _ _ _ good) B D.
 move=> V. have On:=EventPortCommit.EventPortCommit.first_active _ _ _ _ (EventPortCommit.EventPortCommit.unfit _ _ V).
 have X:=EventPortCommit.EventPortCommit.unfit _ _ On.
 have Y:=EventPortCommit.EventPortCommit.first_active _ _ _ _ (EventPortCommit.EventPortCommit.unfit _ _ X).
 exact (EventPortCommit.EventPortCommit.first_active _ _ _ _ (EventPortCommit.EventPortCommit.unfit _ _ Y)).
Qed.
Lemma same:Store.acc 81238%num s=Store.acc 8924%num s /\ TE.vtyp 81238%num te=Fuint 1.
Proof.
 have /andP[U /andP[V /andP[W _]]]:=ty.
 have [_ A]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ RFJointEntry.m93370)) Logic.eq_refl.
 have [T B]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m16747)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in A. rewrite LoExpressionFacts.value_binary !value_ref in B.
 cbn [L.type_of_fexpr] in T,A,B.
 rewrite (wire snap _ _ U) (wire snap _ _ V) in A.
 rewrite (wire snap _ _ U) (wire snap _ _ W) in B T.
 split;last exact T. rewrite A B (path_value snap _ _ _ _ right).
 symmetry. exact (RFJointEntry.comm _ _).
Qed.
Theorem fired (b:bool):Store.acc 1296%num s=[::b] ->
 ~~is_zero (Store.acc 8924%num s)= (ready s && b).
Proof.
 move=> Ok. have B:=path_value snap _ _ _ _ left. rewrite Ok in B.
 destruct b;last first.
 - rewrite andbF. case E:(is_zero (Store.acc 8924%num s));first reflexivity.
   have Clash:=live E. by rewrite B in Clash.
 have /andP[_ /andP[_ /andP[_ /andP[W _]]]]:=ty.
 have [Eq T]:=same.
 have [U A]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m16746)) Logic.eq_refl.
 have [_ D]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m16748)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in A.
 rewrite LoExpressionFacts.value_binary !value_ref in D.
 cbn [L.type_of_fexpr] in A,U,D.
 rewrite (wire snap _ _ W) in A U. rewrite B in A.
 rewrite U T in D.
 have Size:size (Store.acc 81238%num s)= 1.
 { have [_ R0]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m16747)) Logic.eq_refl.
   rewrite R0. have /andP[U1 /andP[_ /andP[W1 _]]]:=ty.
   cbn [L.type_of_fexpr]. rewrite (wire snap _ _ U1) (wire snap _ _ W1).
   by rewrite fit_uint_low size_low. }
 rewrite /ready (path_value snap _ _ _ _ r0) D A -Eq.
 move:Size. by case:(Store.acc 81238%num s)=>[|[|][|q qs]].
Qed.
End Edge.
Print Assumptions fired.
End CSRPortPCQueueIssue.
