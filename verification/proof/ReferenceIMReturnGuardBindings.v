From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import TypeFlowCertificates LoExpressionFacts.
From NutProof Require ReferenceBitwiseGuardExclusionBindings ReferenceBitwiseGuardExclusionTypes DecoderMaskSelectedLow DecoderMaskDisjoint DecoderMaskSemantics DecoderMaskProjection UIntForwardingFacts.
From NutProof Require ReferenceBitwiseGuardExclusion MisaNonCSRReferenceStep MisaReferenceActualChoice.
Module ReferenceIMReturnGuardBindings.
Import ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module N:=MisaNonCSRReferenceStep.MisaNonCSRReferenceStep.
Module S:=MisaReferenceActualChoice.MisaReferenceActualChoice.
Definition im_rows:seq mask_row:=[::row_33445;row_33522;row_33599;row_34278;row_34352;row_34426;row_22386;row_22472;row_22568;row_22654;row_22754;row_22838;row_22919;row_23013;row_23094;row_23191;row_23269;row_23352;row_23433;row_28098;row_28347;row_28704;row_29060;row_29145;row_29230;row_29314;row_29398;row_29483;row_29563;row_29641;row_29719;row_29801;row_29881;row_29962;row_30039;row_30114;row_30189;row_30269;row_30276;row_30289;row_30298;row_30547;row_30795;row_31021;row_31377;row_31682;row_32041;row_32400;row_32743;row_32768;row_32793;row_32818;row_32843;row_32868;row_32893;row_33018;row_33131;row_33211;row_33289;row_33367;row_33676;row_33754;row_33834;row_33911;row_33982;row_34051;row_34128;row_34203;row_34500;row_34575;row_34651].
Definition csr_rows:seq mask_row:=[::row_20870;row_21070].
Lemma members:List.Forall(fun r=>List.In r all_rows)im_rows.
Proof. unfold im_rows;repeat(apply List.Forall_cons;[cbn[all_rows List.In];tauto|]);constructor. Qed.
Lemma csr_members:List.Forall(fun r=>List.In r all_rows)csr_rows.
Proof. unfold csr_rows;repeat(apply List.Forall_cons;[cbn[all_rows List.In];tauto|]);constructor. Qed.
Lemma identities:all(fun r=>guard_id r==class_id r)im_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma csr_identities:all(fun r=>guard_id r==class_id r)csr_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma disjoint:all(fun selected=>all(fun r=>andB(literal32 selected)(mask32 r)!=andB(literal32 r)(mask32 selected))csr_rows)im_rows=true.
Proof. vm_compute;reflexivity. Qed.
End ReferenceIMReturnGuardBindings.
