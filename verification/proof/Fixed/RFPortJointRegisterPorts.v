From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring ForwardNodes.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require LoExpressionFacts.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes.
From NutProof Require ImmediatePayloadNodeSemantics.
From NutFixed Require Import RFPortJointBits RFPortJointDestBits.
From NutFixed Require Import RFPortJointDestTrace.
From NutFixed Require Import RFPortJointDestFull RFPortJointDestinationPick RFPortJointSignature RFPortJointSignatureFlags.
From NutFixed Require Import RFPortJointRS1Mux RFPortJointRS2Mux RFPortJointRegisterKind FixedCSRCommon.
Module RFJointRegisterPorts.
Import RFJointSignature RFJointDestinationPick RFJointRegisterKind FixedCSRCommon.FixedCSRCommon.
Definition sources k:= if sink k \in outputs then
 (pick (gate k) None RFJointDestFull.first == Some (19,15)) &&
 (pick (gate k) None RFJointRS2Mux.first == Some (24,20)) else true.
Lemma table:all sources columns.
Proof. vm_compute;reflexivity. Qed.
Local Opaque columns outputs.
Theorem both {choices phase states st te} (snap:S.snapshot choices phase states st te) k :
 let s:=C.current_values st in
 List.In k columns -> sink k \in outputs ->
 is_zero (Store.acc 11610%num s)=false -> is_zero (Store.acc (gate k) s)=false ->
 Store.acc 26367%num s=extract 19 15 (Store.acc 19145%num s) /\
 Store.acc 50496%num s=extract 24 20 (Store.acc 19145%num s).
Proof.
 move=> s K R Live Hit.
 have T:=N.all_list_member _ _ _ _ table K. rewrite /sources R in T.
 have /andP[/eqP A /eqP B]:=T.
 have L:=RFJointRS1Mux.register snap k Live K Hit.
 have U:=RFJointRS2Mux.register snap k Live K Hit.
 rewrite A in L. rewrite B in U. exact (conj L U).
Qed.
Print Assumptions both.
End RFJointRegisterPorts.
