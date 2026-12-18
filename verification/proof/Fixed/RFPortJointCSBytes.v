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
From NutFixed Require Import RFPortJointCSRoute RFPortCSRInputs RFPortJointCIRFArms RFPortJointCIRFSelector
 RFPortJointCSSelectors RFPortJointCSSelect RFPortJointCSPorts RFPortJointPacket RFPortJointFormat.
From NutFixed Require Import RFPortJointCompressedRFArms RFPortJointCompressedRFSelector.
Module RFJointCSBytes.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes CSRRead RFForwardDecode.
Import RFJointCSSelectors.
Definition imm_code (out:VarOrder.T) := if out==55634%num then RFJointCSSelect.SP4 else if out==55672%num then RFJointCSSelect.SP else if out==55807%num then RFJointCSSelect.CI else RFJointCSSelect.UI.
Definition form out:=RFJointCSSelect.form (imm_code out).
Lemma bridge out:from_nat 5 (imm out)=RFJointCSSelect.value (imm_code out).
Proof. unfold imm,imm_code. by case:(_==_);last (case:(_==_);last case:(_==_)). Qed.
Lemma source {choices phase states st te} (snap:S.snapshot choices phase states st te) out :
 let s:=C.current_values st in Store.acc 85831%num s=from_nat 4 (base out) ->
 C.fit (Fuint 5) (C.fit (Fuint 5) (Store.acc 85737%num s))=
 RFJointCSPorts.expected out (low 32 (Store.acc 83858%num s)).
Proof.
 move=> s. rewrite T.fit_idempotent. unfold RFJointCSPorts.expected,RFJointCSPorts.base,base.
 case:(out==55970%num).
 - move=> Eq. rewrite (RFJointCIRFArms.actual snap 0 (or_introl Logic.eq_refl) Eq). reflexivity.
 case:(out==55807%num).
 - move=> Eq. rewrite (RFJointCIRFArms.actual snap 2 (or_intror (or_introl Logic.eq_refl)) Eq).
   change (C.fit (Fuint 5) (extract 11 7 (Store.acc 83858%num s))=
         extract 11 7 (low 32 (Store.acc 83858%num s))).
   rewrite T.fit_at_width;last by rewrite size_extract.
   by rewrite /extract (low_low _ (Logic.eq_refl true:12<=32)).
 - move=> Eq. rewrite (RFJointCompressedRFArms.actual snap 9 ltac:(do 5 right;by left) Eq). reflexivity.
Qed.
Theorem packet {choices phase states st te} (snap:S.snapshot choices phase states st te) out b :
 let s:=C.current_values st in
 Store.acc 85433%num s=from_nat 4 4 ->
 extract 1 0 (Store.acc 83858%num s)=[::b;false] ->
 Store.acc 85831%num s=from_nat 4 (base out) ->
 Store.acc 85546%num s=from_nat 5 (imm out) ->
 C.fit (Fuint 1) (Store.acc 3349%num s)=[::false] /\
 C.fit (Fuint 5) (Store.acc 3345%num s)=RFJointCSPorts.expected out (low 32 (Store.acc 83858%num s)) /\
 C.fit (Fuint 1) (Store.acc 3348%num s)=[::true] /\
 C.fit (Fuint 5) (Store.acc 3344%num s)=zeros 5 /\ RFJointPacket.path true (form out) s.
Proof.
 move=> s Tag Pair RF Gate.
 have [K I]:=RFJointCSRoute.packet snap true b Tag Pair.
 have [L J]:=RFCSRImmediate.fields snap true Tag.
 change (Store.acc 3349%num s=[::false]) in K.
 change (Store.acc 3345%num s=C.fit (Fuint 5) (Store.acc 85737%num s)) in I.
 change (Store.acc 85378%num s=[::true]) in L.
 change (Store.acc 85374%num s=zeros 5) in J.
 have R:=path_value snap _ _ _ _ (RFCSRInputs.rkind true).
 have A:=path_value snap _ _ _ _ (RFCSRInputs.rsource true).
 change (Store.acc 3348%num s=C.fit (Fuint 1) (Store.acc 85378%num s)) in R.
 change (Store.acc 3344%num s=C.fit (Fuint 5) (Store.acc 85374%num s)) in A.
 rewrite K I R A L J.
 split;first reflexivity. split;first exact (source snap out RF).
 split;first reflexivity. split;first reflexivity.
 rewrite bridge in Gate. exact (RFJointCSSelect.path snap (imm_code out) b Pair Gate).
Qed.
Print Assumptions packet.
End RFJointCSBytes.
