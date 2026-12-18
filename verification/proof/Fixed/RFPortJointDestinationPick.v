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
From NutFixed Require Import RFPortJointDestTrace RFPortJointDestFull RFPortJointDestPrime RFPortJointSignature RFPortJointNonwriter.
Module RFJointDestinationPick.
Import RFJointDestTrace.
Definition range:Type:=option (nat * nat).
Definition slice (s:Store.t) w (o:range):=
 if o is Some hl then extract hl.1 hl.2 (word s) else zeros w.
Fixpoint pick (k:VarOrder.T) (reuse:range) (xs:seq arm):range:=
 match xs with
 | [::]=>None
 | a::rest=>if flag a==k then match leaf a with Cut h l _ _=>Some (h,l)| Shared=>reuse end
            else pick k reuse rest
 end.
Definition eligible x:=(x \in map RFJointSignature.gate RFJointSignature.columns) ||
   (x \in map RFJointSignature.gate RFJointNonwriter.others).
Definition table:=all (fun a=>eligible (flag a)).
Definition full k:=pick k (pick k None RFJointDestFull.first) RFJointDestFull.second.
Definition prime k:=pick k (pick k None RFJointDestPrime.first) RFJointDestPrime.second.
Lemma checked: [&& table RFJointDestFull.first,table RFJointDestFull.second,table RFJointDestPrime.first &
 table RFJointDestPrime.second].
Proof. vm_compute;reflexivity. Qed.
Local Opaque RFJointDestFull.first RFJointDestFull.second RFJointDestPrime.first RFJointDestPrime.second.
Section Run.
Variables (s:Store.t) (k:VarOrder.T).
Hypothesis On:forall x,eligible x -> CSRRead.enabled s x=(x==k).
Lemma route w reuse xs:table xs ->
 output s w (slice s w reuse) xs=slice s w (pick k reuse xs).
Proof.
 elim:xs=>[|a rest IH];first reflexivity.
 move/andP=>[X R]. cbn [output pick]. rewrite (On _ X).
 case:(flag a==k);last exact (IH R).
 unfold field_value. by destruct (leaf a).
Qed.
Theorem full_value:RFJointDestFull.value s=slice s 5 (full k).
Proof.
 have /and4P [A B _ _]:=checked.
 unfold RFJointDestFull.value,full.
 rewrite (route 5 None _ A). exact (route 5 _ _ B).
Qed.
Theorem prime_value:RFJointDestPrime.value s=slice s 3 (prime k).
Proof.
 have /and4P [_ _ A B]:=checked.
 unfold RFJointDestPrime.value,prime.
 rewrite (route 3 None _ A). exact (route 3 _ _ B).
Qed.
End Run.
Print Assumptions full_value.
Print Assumptions prime_value.
End RFJointDestinationPick.
