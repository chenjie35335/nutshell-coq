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
From NutFixed Require Import RFPortJointRS1Mux RFPortJointRS2Mux RFPortJointPairKind FixedCSRCommon.
From NutFixed Require Import RFPortJointDestPrime.
Module RFJointPairPorts.
Import FixedCSRCommon.FixedCSRCommon CSRRead RFJointBits RFJointDestBits RFJointDestTrace RFJointSignature RFJointPairKind RFJointDestinationPick.
Definition right:=[::
 Arm 56585%num 52061%num 56587%num (Cut 4 2 52250%num [::(4,52251%num);(6,56607%num);(9,52252%num);(15,19145%num)]);
 Arm 56586%num 52255%num 56589%num (Cut 4 2 52442%num [::(4,52443%num);(6,56606%num);(9,52444%num);(15,19145%num)]);
 Arm 56588%num 52573%num 56591%num (Cut 4 2 52870%num [::(4,52871%num);(6,56605%num);(9,52872%num);(12,52873%num);(15,19145%num)]);
 Arm 56590%num 53980%num 56593%num (Cut 4 2 54161%num [::(4,54162%num);(6,56604%num);(9,54163%num);(15,19145%num)]);
 Arm 56592%num 54166%num 56595%num (Cut 4 2 54346%num [::(4,54347%num);(6,56603%num);(9,54348%num);(15,19145%num)]);
 Arm 56594%num 54351%num 56597%num (Cut 4 2 54531%num [::(4,54532%num);(6,56602%num);(9,54533%num);(15,19145%num)]);
 Arm 56596%num 54536%num 56599%num (Cut 4 2 54714%num [::(4,54715%num);(6,56601%num);(9,54716%num);(15,19145%num)]);
 Arm 56598%num 56287%num 56600%num (Cut 4 2 56608%num [::(4,56609%num);(6,56610%num);(9,56611%num);(12,56612%num);(15,19145%num)])].
Lemma valid:hit 56587%num (ext 4 2 52250%num) && check 3 56587%num right &&
 hit 56584%num (CSRRead.gate (ref 11610%num) (ref 56585%num) (num 3 (zeros 3))) &&
 hit 52215%num (ref 56584%num) && RFJointDestinationPick.table right.
Proof. vm_compute;reflexivity. Qed.
Definition sources k:=if sink k \in outputs then
 (prime (RFJointSignature.gate k)==Some (9,7)) &&
 (pick (RFJointSignature.gate k) None right==Some (4,2)) else true.
Lemma both:all sources columns.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Theorem ports {choices phase states st te} (snap:S.snapshot choices phase states st te) k :
 let s:=C.current_values st in
 List.In k columns -> sink k \in outputs ->
 is_zero (Store.acc 11610%num s)=false -> is_zero (Store.acc (RFJointSignature.gate k) s)=false ->
 good te s 52249%num 3 (extract 9 7 (Store.acc 19145%num s)) /\
 good te s 52215%num 3 (extract 4 2 (Store.acc 19145%num s)).
Proof.
 move=> s K Row Live X.
 have Rule:forall x,eligible x -> CSRRead.enabled s x=(x==RFJointSignature.gate k).
 { move=> x H. exact (RFJointSignatureFlags.selected snap k x K X H). }
 have T:=N.all_list_member _ _ _ _ both K. rewrite /sources Row in T. have /andP[/eqP A /eqP B]:=T.
 split.
 - have First:=RFJointDestPrime.actual snap Live. rewrite (prime_value s _ Rule) A in First. exact First.
 - have /andP[/andP[/andP[/andP[H One] G] Z] Allowed]:=valid.
   have Seed:=raw snap _ _ _ _ H.
   have Calc:=calculate snap 3 56587%num _ right Seed One.
   change (good te s 56585%num 3 (output s 3 (slice s 3 None) right)) in Calc.
   rewrite (route s _ Rule 3 None right Allowed) B in Calc.
   have M:=choose snap 3 56584%num 11610%num 56585%num None _ (zeros 3) G Calc Logic.eq_refl.
   have On:CSRRead.enabled s 11610%num=true by rewrite /CSRRead.enabled Live.
   rewrite On in M. exact (alias snap _ _ _ _ Z M).
Qed.
Print Assumptions ports.
End RFJointPairPorts.
