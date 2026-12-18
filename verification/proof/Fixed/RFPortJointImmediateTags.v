From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone DecoderMaskSemantics.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
From NutFixed Require Import CheckerSnapshot.
From NutFixed Require Import RFPortJointSignature RFPortJointSignatureMask RFPortJointField.
From NutFixed Require Import CheckerRows.
From NutFixed Require Import RFPortJointWBMatch RFPortJointWBTable RFPortJointWBExtras RFPortJointSignatureExtras RFPortJointWBPriority CSRPortDecoderTable.
From NutFixed Require Import CSRPortPriority RFPortJointWBSkip CSRPortDecoderFault CSRPortDecoderOverride CSRPortDecoderPaths.
From NutFixed Require Import RFPortJointWBKind RFPortJointSignatureBits RFPortJointWBEncoding.
From NutFixed Require Import RFPortJointRegisterKind RFPortJointRegisterTags RFPortJointImmFlag RFPortJointImmValue RFPortJointRS1Mux RFPortJointDestFull RFPortJointDestinationPick.
Module RFJointImmediateTags.
Import RFJointSignature RFJointSignatureMask RFJointWBKind.
Definition outputs:=[::58444%num;58564%num;58683%num;58802%num;61194%num;61309%num;61422%num;61535%num;61647%num;61759%num;61871%num;61984%num;62099%num].
Definition witness (out:VarOrder.T):VarOrder.T:=
 if out==58444%num then 57825%num else
 if out==58564%num then 57950%num else
 if out==58683%num then 58074%num else
 if out==58802%num then 58323%num else
 if out==61194%num then 60252%num else
 if out==61309%num then 60372%num else
 if out==61422%num then 60845%num else
 if out==61535%num then 60018%num else
 if out==61647%num then 60135%num else
 if out==61759%num then 60490%num else
 if out==61871%num then 60607%num else
 if out==61984%num then 60725%num else
 if out==62099%num then 61080%num else
 0%num.
Definition op out:=RFJointRegisterTags.op (witness out).
Definition properties k :=
 let out:=sink k in if out \in outputs then
 [&& answer k==Some (from_nat 4 4),RFJointSignatureBits.fixes k 1 0 [::true;true],
     RFJointRegisterTags.evaluate k D.FU==Some (from_nat 3 0),
     RFJointRegisterTags.evaluate k D.Function==Some (from_nat 7 (op out)),
     witness out \in RFJointRegisterKind.outputs,
     RFJointRegisterTags.fu (witness out)==0,
     RFJointDestinationPick.pick (gate k) None RFJointDestFull.first==Some (19,15) &
     RFJointImmFlag.sign (gate k)!=None]
 else true.
Lemma table : all properties columns.
Proof. vm_compute;reflexivity. Qed.
Lemma count : size (filter (fun k=>sink k \in outputs) columns) = 13.
Proof. vm_compute;reflexivity. Qed.
End RFJointImmediateTags.
