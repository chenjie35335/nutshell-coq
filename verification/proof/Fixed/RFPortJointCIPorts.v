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
From NutFixed Require Import RFPortJointRS1Mux RFPortJointRS2Mux RFPortJointCIKind FixedCSRCommon.
From NutFixed Require Import RFPortJointDestPrime.
From NutFixed Require Import RFPortJointCISelectors.
Module RFJointCIPorts.
Import FixedCSRCommon.FixedCSRCommon CSRRead RFJointBits RFJointDestBits RFJointDestTrace RFJointSignature RFJointCIKind RFJointDestinationPick.
Definition base:=RFJointCISelectors.base.
Definition chosen (out:VarOrder.T):=
 if out==55059%num then 55015%num else if out==55211%num then 55167%num else 55322%num.
Definition index out s:=
 if base out==0 then zeros 5 else if base out==2 then Store.acc 19664%num s else Store.acc (chosen out) s.
Definition expected out word:=
 if base out==0 then zeros 5 else if base out==2 then extract 11 7 word else extract 9 7 word++[::true;false].
Definition sources k:=if sink k \in outputs then
 if base (sink k)==0 then true else if base (sink k)==2 then
 full (RFJointSignature.gate k)==Some (11,7) else
 (RFJointDestinationPick.prime (RFJointSignature.gate k)==Some (9,7)) &&
 hit (chosen (sink k)) (bin Bcat (num 2 [::true;false]) (ref 52249%num)) else true.
Lemma both:all sources columns.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Theorem ports {choices phase states st te} (snap:S.snapshot choices phase states st te) k :
 let s:=C.current_values st in
 List.In k columns -> sink k \in outputs ->
 is_zero (Store.acc 11610%num s)=false -> is_zero (Store.acc (RFJointSignature.gate k) s)=false ->
 index (sink k) s=expected (sink k) (Store.acc 19145%num s).
Proof.
 move=> s K Row Live X.
 have Rule:forall x,eligible x -> CSRRead.enabled s x=(x==RFJointSignature.gate k).
 { move=> x H. exact (RFJointSignatureFlags.selected snap k x K X H). }
 have T:=N.all_list_member _ _ _ _ both K. rewrite /sources Row in T.
 unfold index,expected. case:(base (sink k)==0) in T |- *;first reflexivity.
 case:(base (sink k)==2) in T |- *.
 - have First:=RFJointDestFull.actual snap Live. rewrite (full_value s _ Rule) (eqP T) in First.
   exact (proj1 (proj2 First)).
 - have /andP[/eqP A B]:=T.
   have First:=RFJointDestPrime.actual snap Live. rewrite (prime_value s _ Rule) A in First.
   exact (proj1 (proj2 (RFJointDestBits.prime snap _ B _ First))).
Qed.
Print Assumptions ports.
End RFJointCIPorts.
