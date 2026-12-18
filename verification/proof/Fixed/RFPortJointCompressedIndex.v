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
From NutFixed Require Import RFPortJointDestPrime RFPortJointDestinationPick RFPortJointSignature RFPortJointSignatureFlags.
Module RFJointCompressedIndex.
Import CSRRead RFJointBits RFJointDestBits RFJointDestTrace RFJointDestPrime RFJointDestinationPick.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary first.
Lemma prime_src {choices phase states state te} (snap:S.snapshot choices phase states state te) x :
 hit x (bin Bcat (num 2 [::true;false]) (ref 56156%num)) ->
 forall b,good te (C.current_values state) 56156%num 3 b -> good te (C.current_values state) x 5 (b++[::true;false]).
Proof.
 move=> H b [Y [V L]].
 have [A B]:=P.cat_node _ _ _ _ _ x (num 2 [::true;false]) (ref 56156%num) 2 3 [::true;false] b
 Logic.eq_refl Logic.eq_refl Logic.eq_refl Y Logic.eq_refl V Logic.eq_refl L (S.nodes snap _ _ (find_member _ H)).
 split;first exact A. split;first exact B. by rewrite size_cat L.
Qed.
Theorem actual {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 let s:=C.current_values state in
 is_zero (Store.acc 11610%num s)=false -> Store.acc 56717%num s=output s 3 (zeros 3) RFJointDestPrime.first++[::true;false].
Proof.
 cbn zeta. move=> Live.
 have /andP[/andP[/andP[/andP[/andP[/andP[H First] G] A] Second] J] B]:=skeleton.
 have Seed:=raw snap _ _ _ _ H.
 have One:=calculate snap 3 75683%num _ first Seed First.
 rewrite first_uses_only_cuts in One.
 have M:=choose snap 3 75680%num 11610%num 75681%num None _ (zeros 3) G One Logic.eq_refl.
 have On:CSRRead.enabled (C.current_values state) 11610%num=true by rewrite /CSRRead.enabled Live.
 rewrite On in M.
 have Wire:=alias snap _ _ _ _ A M.
 have H1:hit 56717%num (bin Bcat (num 2 [::true;false]) (ref 56156%num)) by vm_compute;reflexivity.
 exact (proj1 (proj2 (prime_src snap _ H1 _ Wire))).
Qed.
Theorem register {choices phase states state te} (snap:S.snapshot choices phase states state te) k :
 let s:=C.current_values state in
 is_zero (Store.acc 11610%num s)=false ->
 List.In k RFJointSignature.columns ->
 is_zero (Store.acc (RFJointSignature.gate k) s)=false ->
 Store.acc 56717%num s=slice s 3 (pick (RFJointSignature.gate k) None first)++[::true;false].
Proof.
 move=> s Live K X. rewrite (actual snap Live).
 have /and4P [_ _ A _]:=checked.
 have Rule:forall x,eligible x -> ForwardNodes.CSRRead.enabled s x=(x==RFJointSignature.gate k).
 { move=> x H. exact (RFJointSignatureFlags.selected snap k x K X H). }
 by rewrite (route s _ Rule 3 None first A).
Qed.
Print Assumptions register.
End RFJointCompressedIndex.
