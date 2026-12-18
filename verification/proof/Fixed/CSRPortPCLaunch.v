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
From NutFixed Require Import ForwardNodes RFPortJointEntry CSRPortPCQueueIssue
 CSRPortPCFIFO CSRPortPCSpan CSRPortPCXGate.
Module CSRPortPCLaunch.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCSpan.CSRPortPCSpan CSRPortPCXGate.CSRPortPCXGate.
Lemma output:chain S.table S.base regs 1 8431%num 76401%num [::94037;23128].
Proof. vm_compute;reflexivity. Qed.
Lemma m23079:check_node dictionary lo_module_0_stmt_23079.
Proof. vm_compute;reflexivity. Qed.
Lemma m23080:check_node dictionary lo_module_0_stmt_23080.
Proof. vm_compute;reflexivity. Qed.
Lemma m23081:check_node dictionary lo_module_0_stmt_23081.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary.
Section Edge.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma permission:pop s=true -> is_zero (Store.acc 76401%num s)=false.
Proof.
 unfold pop. rewrite -(proj1 (CSRPortPCQueueIssue.CSRPortPCQueueIssue.same snap)).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ CSRPortPCQueueIssue.CSRPortPCQueueIssue.m16747)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V.
 rewrite V (path_value snap _ _ _ _ output).
 move=> Enabled.
 exact (EventPortCommit.EventPortCommit.unfit _ _ (EventPortCommit.EventPortCommit.first_active _ _ _ _
    (EventPortCommit.EventPortCommit.unfit _ _ (negbTE Enabled)))).
Qed.
Lemma active:launched s=true -> occupied s=true.
Proof.
 move=> Hit.
 have E:=EventPortCommit.EventPortCommit.from_capture snap (negbTE Hit).
 rewrite (path_value snap _ _ _ _ EventPortCommit.EventPortCommit.entry) in E.
 have D:is_zero (C.fit (Fuint 1) (Store.acc 7680%num s))=false by rewrite E.
 by rewrite /occupied (EventPortCommit.EventPortCommit.unfit _ _ D).
Qed.
Theorem go:size (Store.acc 7680%num s)= 1 ->
 pop s=true -> occupied s=true -> launched s=true.
Proof.
 move=> Size Request Valid. have Ready:=permission Request.
 have [U A]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m23079)) Logic.eq_refl.
 have [V B]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m23080)) Logic.eq_refl.
 have [_ D]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m23081)) Logic.eq_refl.
 have [_ F0]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ RFJointEntry.m93363)) Logic.eq_refl.
 have Eq:Store.acc 76446%num s=Store.acc 8856%num s by rewrite (RFJointEntry.fire snap) F0 B.
 have /andP[_ /andP[_ /andP[_ /andP[W _]]]]:=EventPortCommit.EventPortCommit.bits1.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in A.
 rewrite LoExpressionFacts.value_binary !value_ref in D.
 rewrite LoExpressionFacts.value_binary !value_ref in B.
 cbn [L.type_of_fexpr] in A,U,D,B,V.
 rewrite (wire snap _ _ W) in A U.
 rewrite (wire snap _ _ RFJointEntry.t8353) (wire snap _ _ RFJointEntry.t8918) in V B.
 have Word:=EventPortCommit.EventPortCommit.bit_true _ Size (negbTE Valid).
 rewrite (path_value snap _ _ _ _ EventPortCommit.EventPortCommit.entry) Word in A.
 rewrite U V A in D.
 unfold launched. case Off:(is_zero (Store.acc 8856%num s));last reflexivity.
 rewrite -Eq in Off.
 have Width:size (Store.acc 76446%num s)= 1 by rewrite B fit_uint_low size_low.
 by rewrite D (EventPortCommit.EventPortCommit.bit_false _ Width Off) in Ready.
Qed.
End Edge.
Print Assumptions go.
End CSRPortPCLaunch.
