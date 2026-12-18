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
From NutFixed Require Import RFPortJointNoAGates.
From NutFixed Require Import RFPortJointClockPins RFPortJointPageTypes RFPortJointBits.
From NutFixed Require Import RFPortJointWBEnable CSRPortIdleControl RFPortJointHazardSilent CSRPortData.
From NutFixed Require Import RFPortJointHazardFault.
From NutFixed Require Import CSRPortIFUFaultPage.
Module CSRPortIFUTrapData.
Import CheckerRows.CheckerRows ForwardNodes CSRPortData.CSRPortData.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Definition safe (x:Store.t) :=
 active x 76022%num=false /\ active x 76025%num=false /\
 active x 78344%num=false /\ active x 78342%num=false.
Lemma no_page : Store.acc 76059%num s=[::false] ->
 active s 78344%num=false /\ active s 78342%num=false.
Proof.
 move=> No. have [A B]:=CSRPortIFUFaultPage.CSRPortIFUFaultPage.silent snap No. by rewrite /active A B.
Qed.
Theorem lsu : Store.acc 76059%num s=[::false] ->
 Store.acc 76024%num s=[::false] -> Store.acc 76021%num s=[::false] -> safe s.
Proof.
 move=> Page Load Store.
 split;last split.
 - by rewrite /active (path_value snap _ _ _ _ RFJointHazardFault.sm) Store.
 - by rewrite /active (path_value snap _ _ _ _ RFJointHazardFault.lm) Load.
 exact (no_page Page).
Qed.
Theorem mdu : Store.acc 8367%num s=from_nat 3 2 ->
 Store.acc 80126%num s=[::true] -> Store.acc 80464%num s=[::false] -> safe s.
Proof.
 move=> Mul Idle PF.
 have Off:active s 76071%num=false.
 { case H:(active s 76071%num);last reflexivity.
   have L:Store.acc 76071%num s<>[::false] by move=> Eq;rewrite /active Eq in H.
   have Z:=RFJointNoAGates.active snap L. by rewrite Z in Mul. }
 have A:active s 80126%num=true by rewrite /active Idle.
 have [B D]:=CSRPortIdleControl.CSRPortIdleControl.lsu snap Off A.
 rewrite (RFJointClockPins.page snap) in PF.
 exact (conj B (conj D (no_page PF))).
Qed.
End Run.
Print Assumptions lsu.
Print Assumptions mdu.
End CSRPortIFUTrapData.
