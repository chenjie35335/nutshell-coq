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
From NutFixed Require Import RFPortJointRS1Mux RFPortJointRS2Mux RFPortJointCMKind FixedCSRCommon.
From NutFixed Require Import RFPortJointDestPrime.
From NutFixed Require Import RFPortJointCMSelectors.
From NutFixed Require Import RFPortJointRS2Mux.
Module RFJointCMPorts.
Import FixedCSRCommon.FixedCSRCommon CSRRead RFJointBits RFJointDestBits RFJointDestTrace RFJointSignature RFJointCMKind RFJointDestinationPick.
Import RFJointCMSelectors.
Definition index (r:bool) out (s:Store.t):=
 if cmove out then (if r then zeros 5 else Store.acc 50496%num s) else Store.acc (if r then 50496%num else 19664%num) s.
Definition expected (r:bool) out b:=
 if cmove out then (if r then zeros 5 else extract 6 2 b) else (if r then extract 6 2 b else extract 11 7 b).
Definition sources k:=if sink k \in outputs then
 (full (RFJointSignature.gate k)==Some (11,7)) &&
 (pick (RFJointSignature.gate k) None RFJointRS2Mux.first==Some (6,2)) else true.
Lemma both:all sources columns.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Theorem ports {choices phase states st te} (snap:S.snapshot choices phase states st te) k :
 let s:=C.current_values st in
 List.In k columns -> sink k \in outputs ->
 is_zero (Store.acc 11610%num s)=false -> is_zero (Store.acc (RFJointSignature.gate k) s)=false ->
 forall r, index r (sink k) s=expected r (sink k) (Store.acc 19145%num s).
Proof.
 move=> s K Row Live X.
 have Rule:forall x,eligible x -> CSRRead.enabled s x=(x==RFJointSignature.gate k).
 { move=> x H. exact (RFJointSignatureFlags.selected snap k x K X H). }
 have T:=N.all_list_member _ _ _ _ both K. rewrite /sources Row in T.
 have /andP[/eqP A /eqP B]:=T.
 have First:=RFJointDestFull.actual snap Live. rewrite (full_value s _ Rule) A in First.
 have L:=proj1 (proj2 First).
 have H:=RFJointRS2Mux.register snap _ Live K X. rewrite B in H.
 change (Store.acc 50496%num s=extract 6 2 (Store.acc 19145%num s)) in H.
 move=> r. unfold index,expected. case:(cmove _) ;case:r;[reflexivity|exact H|exact H|exact L].
Qed.
Print Assumptions ports.
End RFJointCMPorts.
