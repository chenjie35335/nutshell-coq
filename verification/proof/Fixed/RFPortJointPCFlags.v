From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerWiring.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require LoExpressionFacts.
Import CheckerRows.CheckerRows.
From NutFixed Require Import ForwardNodes.
Import ForwardNodes.ForwardNodes.
From NutProof Require ValueFlowCertificates.
From NutProof Require Import ValueFlowTypedTargets.
From NutFixed Require Import DUTAdd64Cone.
From NutFixed Require Import RFPortForwardSelect RFPortForwardTypes.
From NutFixed Require Import RFPortForwardMux RFPortJointBits CommitPCContract.
From NutFixed Require Import RFPortJointPCIssue RFPortForwardDependency.
Module RFJointPCFlags.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary.
Theorem controls {choices phase states state te} (snap:S.snapshot choices phase states state te):
 let s:=C.current_values state in
 Store.acc 8503%num s=[::true] ->
 Store.acc 8499%num s=zeros 5 ->
 RFJointPCIssue.controls s.
Proof.
 move=> s PC Zero. split;first exact PC.
 have [ex A]:=RFForwardTypes.bit81210 snap.
 have [wb B]:=RFForwardTypes.bit81384 snap.
 have E:=RFForwardDependency.selected snap false true.
 have W:=RFForwardDependency.selected snap false false.

 split.
 - destruct ex;last exact A.
   have Bad:=proj1 (E ltac:(change (RFForwardDependency.live (Store.acc 81222%num (C.current_values state))=true);rewrite A;reflexivity)).
   change ((to_nat (Store.acc 8499%num s)==0)=false) in Bad. rewrite Zero in Bad. discriminate.
 - destruct wb;last exact B.
   have Bad:=proj1 (W ltac:(change (RFForwardDependency.live (Store.acc 81396%num (C.current_values state))=true);rewrite B;reflexivity)).
   change ((to_nat (Store.acc 8499%num s)==0)=false) in Bad. rewrite Zero in Bad. discriminate.
Qed.
Print Assumptions controls.
End RFJointPCFlags.
