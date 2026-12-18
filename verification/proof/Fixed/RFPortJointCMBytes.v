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
From NutFixed Require Import RFPortJointCMFields RFPortCSRInputs RFPortJointCMLeftArms RFPortJointCMRightArms
 RFPortJointCMLeftSelector RFPortJointCMRightSelector RFPortJointCMSelectors RFPortJointCMPorts.
Module RFJointCMBytes.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes CSRRead RFForwardDecode.
Lemma arrow:hit 85734%num (ref 85735%num).
Proof. vm_compute;reflexivity. Qed.
Import RFJointCMSelectors RFJointCMPorts.
Lemma trim6 s:C.fit (Fuint 5) (extract 6 2 s)=extract 6 2 (low 32 s).
Proof.
 rewrite T.fit_at_width;last by rewrite size_extract.
 by rewrite /extract (low_low _ (Logic.eq_refl true:7<=32)).
Qed.
Lemma trim11 s:C.fit (Fuint 5) (extract 11 7 s)=extract 11 7 (low 32 s).
Proof.
 rewrite T.fit_at_width;last by rewrite size_extract.
 by rewrite /extract (low_low _ (Logic.eq_refl true:12<=32)).
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Theorem packet {choices phase states st te} (snap:S.snapshot choices phase states st te) out:
 let s:=C.current_values st in
 Store.acc 85433%num s=from_nat 4 5 ->
 extract 1 0 (Store.acc 83858%num s)=[::false;true] ->
 Store.acc 85831%num s=from_nat 4 (base out) -> Store.acc 85800%num s=from_nat 3 (rhs out) ->
 C.fit (Fuint 1) (Store.acc 3349%num s)=[::false] /\
 C.fit (Fuint 5) (Store.acc 3345%num s)=expected false out (low 32 (Store.acc 83858%num s)) /\
 C.fit (Fuint 1) (Store.acc 3348%num s)=[::false] /\
 C.fit (Fuint 5) (Store.acc 3344%num s)=expected true out (low 32 (Store.acc 83858%num s)).
Proof.
 move=> s Tag Pair First Second.
 have Left:List.In (base out) RFJointCMLeftSelector.allowed by unfold base;case:(cmove out);[do 2 right;by left|right;by left].
 have Right:List.In (rhs out) RFJointCMRightSelector.allowed by unfold rhs;case:(cmove out);[by left|do 2 right;by left].
 have One:=RFJointCMLeftArms.actual snap _ Left First.
 have Two:=RFJointCMRightArms.actual snap _ Right Second.
 have [Ty Mid]:=read snap _ _ arrow Logic.eq_refl.
 rewrite /ref T.value_ref in Mid. cbn [E.type_of_fexpr] in Mid.
 change (TE.vtyp 85734%num te=TE.vtyp 85735%num te) in Ty.
 have Width:TE.vtyp 85734%num te=Fuint 5:=RFCSRFormat.types snap _ _ (RFJointCMFields.mid true).
 rewrite -Ty Width Two in Mid.
 have [K I]:=RFJointCMFields.left snap true Tag Pair.
 have [L J]:=RFJointCMFields.right snap true Tag Pair.
 change (Store.acc 3349%num s=[::false]) in K.
 change (Store.acc 3345%num s=C.fit (Fuint 5) (Store.acc 85737%num s)) in I.
 change (Store.acc 85378%num s=[::false]) in L.
 change (Store.acc 85374%num s=C.fit (Fuint 5) (Store.acc 85734%num s)) in J.
 have R:=path_value snap _ _ _ _ (RFCSRInputs.rkind true).
 have A:=path_value snap _ _ _ _ (RFCSRInputs.rsource true).
 change (Store.acc 3348%num s=C.fit (Fuint 1) (Store.acc 85378%num s)) in R.
 change (Store.acc 3344%num s=C.fit (Fuint 5) (Store.acc 85374%num s)) in A.
 rewrite K I R A L J One Mid.
 rewrite !T.fit_idempotent. unfold expected,base,rhs. case:(cmove out).
 - exact (conj Logic.eq_refl (conj (trim6 _) (conj Logic.eq_refl Logic.eq_refl))).
 - exact (conj Logic.eq_refl (conj (trim11 _) (conj Logic.eq_refl (trim6 _)))).
Qed.
Print Assumptions packet.
End RFJointCMBytes.
