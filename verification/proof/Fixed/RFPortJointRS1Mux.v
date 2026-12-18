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
Module RFJointRS1Mux.
Import CSRRead RFJointBits RFJointDestBits RFJointDestTrace RFJointDestFull RFJointDestinationPick.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary first.
Theorem actual {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 let s:=C.current_values state in
 is_zero (Store.acc 11610%num s)=false -> Store.acc 26367%num s=output s 5 (zeros 5) RFJointDestFull.first.
Proof.
 cbn zeta. move=> Live.
 have /andP[/andP[/andP[/andP[/andP[/andP[H First] G] A] Second] J] B]:=skeleton.
 have Seed:=raw snap _ _ _ _ H.
 have One:=calculate snap 5 73778%num _ first Seed First.
 rewrite first_uses_only_cuts in One.
 have M:=choose snap 5 73775%num 11610%num 73776%num None _ (zeros 5) G One Logic.eq_refl.
 have On:CSRRead.enabled (C.current_values state) 11610%num=true by rewrite /CSRRead.enabled Live.
 rewrite On in M.
 have Wire:=alias snap _ _ _ _ A M.
 exact (proj1 (proj2 Wire)).
Qed.
Theorem register {choices phase states state te} (snap:S.snapshot choices phase states state te) k :
 let s:=C.current_values state in
 is_zero (Store.acc 11610%num s)=false ->
 List.In k RFJointSignature.columns ->
 is_zero (Store.acc (RFJointSignature.gate k) s)=false ->
 Store.acc 26367%num s=slice s 5 (pick (RFJointSignature.gate k) None first).
Proof.
 move=> s Live K X. rewrite (actual snap Live).
 have /and4P [A _ _ _]:=checked.
 have Rule:forall x,eligible x -> ForwardNodes.CSRRead.enabled s x=(x==RFJointSignature.gate k).
 { move=> x H. exact (RFJointSignatureFlags.selected snap k x K X H). }
 exact (route s _ Rule 5 None first A).
Qed.
Print Assumptions register.
End RFJointRS1Mux.
