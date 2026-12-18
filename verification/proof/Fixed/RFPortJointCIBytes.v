From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutFixed Require Import CheckerRows CheckerWiring ForwardNodes DUTAdd64Cone.
From NutProof Require Import ValueFlowCertificates LoExpressionFacts.
From NutProof Require Import ValueFlowTypedTargets TypeFlowCertificates ImmediatePayloadNodeSemantics.
From NutFixed Require Import RFPortCSRFormat RFPortCSRImmediate RFPortForwardDecode.
From NutFixed Require Import RFPortJointCIRoute RFPortCSRInputs RFPortJointCIRFArms RFPortJointCIRFSelector
 RFPortJointCISelectors RFPortJointCISelect RFPortJointCIPorts RFPortJointPacket RFPortJointFormat.
Module RFJointCIBytes.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes CSRRead RFForwardDecode.
Import RFJointCISelectors.
Definition form out:=if sign out then RFJointFormat.CI else RFJointFormat.LI.
Lemma known out:List.In (base out) RFJointCIRFSelector.allowed.
Proof.
 unfold base. case:(out==56099%num);first by left.
 case:(_ || _);[by right;left|by right;right;left].
Qed.
Lemma trim out s:
 C.fit (Fuint 5) (C.fit (Fuint 5) (RFJointCIRFArms.payload s (base out)))=
 RFJointCIPorts.expected out (low 32 (Store.acc 83858%num s)).
Proof.
 rewrite T.fit_idempotent. unfold RFJointCIPorts.expected,RFJointCIPorts.base,base.
 case:(out==56099%num);first reflexivity.
 case:(_ || _).
 - change (C.fit (Fuint 5) (extract 11 7 (Store.acc 83858%num s))=
         extract 11 7 (low 32 (Store.acc 83858%num s))).
   rewrite T.fit_at_width;last by rewrite size_extract.
   by rewrite /extract (low_low _ (Logic.eq_refl true:12<=32)).
 - change (C.fit (Fuint 5) (extract 9 7 (Store.acc 83858%num s)++[::true;false])=
         extract 9 7 (low 32 (Store.acc 83858%num s))++[::true;false]).
   rewrite T.fit_at_width;last by rewrite size_cat size_extract.
   by rewrite /extract (low_low _ (Logic.eq_refl true:10<=32)).
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Theorem packet {choices phase states st te} (snap:S.snapshot choices phase states st te) out b :
 let s:=C.current_values st in
 Store.acc 85433%num s=from_nat 4 4 ->
 extract 1 0 (Store.acc 83858%num s)=[::b;~~b] ->
 Store.acc 85831%num s=from_nat 4 (base out) ->
 Store.acc 85546%num s=from_nat 5 (imm out) ->
 C.fit (Fuint 1) (Store.acc 3349%num s)=[::false] /\
 C.fit (Fuint 5) (Store.acc 3345%num s)=RFJointCIPorts.expected out (low 32 (Store.acc 83858%num s)) /\
 C.fit (Fuint 1) (Store.acc 3348%num s)=[::true] /\
 C.fit (Fuint 5) (Store.acc 3344%num s)=zeros 5 /\ RFJointPacket.path true (form out) s.
Proof.
 move=> s Tag Pair RF Gate.
 have One:=RFJointCIRFArms.actual snap _ (known out) RF.
 have [K I]:=RFJointCIRoute.packet snap true b Tag Pair.
 have [L J]:=RFCSRImmediate.fields snap true Tag.
 change (Store.acc 3349%num s=[::false]) in K.
 change (Store.acc 3345%num s=C.fit (Fuint 5) (Store.acc 85737%num s)) in I.
 change (Store.acc 85378%num s=[::true]) in L.
 change (Store.acc 85374%num s=zeros 5) in J.
 have R:=path_value snap _ _ _ _ (RFCSRInputs.rkind true).
 have A:=path_value snap _ _ _ _ (RFCSRInputs.rsource true).
 change (Store.acc 3348%num s=C.fit (Fuint 1) (Store.acc 85378%num s)) in R.
 change (Store.acc 3344%num s=C.fit (Fuint 5) (Store.acc 85374%num s)) in A.
 rewrite K I R A L J One.
 split;first reflexivity. split;first exact (trim out s).
 split;first reflexivity. split;first reflexivity.
 exact (RFJointCISelect.path snap (sign out) b Pair Gate).
Qed.
Print Assumptions packet.
End RFJointCIBytes.
