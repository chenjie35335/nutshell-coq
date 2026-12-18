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
From NutFixed Require Import RFPortJointPageFinish RFPortJointTokenTypes RFPortJointTokenCapture.
From NutFixed Require Import RFPortJointTokenInput RFPortJointClockEX  TLBExecution PCPortRegisters.
From NutFixed Require Import CSRPortCandidate CSRPortUnitRetire CSRPortIFUSatpHold CSRPortIFUFlags CSRPortIFURedirectCause.
Module RFJointHitSatp.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins ActualFlatEdgeView ActualRegisterLane
 CSRPortIFUFlags.CSRPortIFUFlags CSRPortIFURedirectCause.CSRPortIFURedirectCause.
Lemma p76042:chain S.table S.base CheckerWiring.regs 1 76042%num 2%num [::23538;94048;102334].
Proof. vm_compute;reflexivity. Qed.
Lemma reset:chain S.table S.base CheckerWiring.regs 1 1297%num 2%num [::102334].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp.
Section Pair.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store w).
Local Notation snap:=(PCPortRegisters.PCPortRegisters.snap v).
Lemma hold: is_zero (Store.acc 1297%num x)=true -> Store.acc 8367%num x=from_nat 3 1 ->
 Store.acc 76565%num y=C.fit (Fuint 64) (Store.acc 76565%num x).
Proof.
 move=> Warm Unit.
 apply (CSRPortIFUSatpHold.CSRPortIFUSatpHold.preserve v w).
 - unfold lane_store in Warm |- *. rewrite (path_value snap _ _ _ _ reset) in Warm.
   by rewrite (path_value snap _ _ _ _ p76042).
 - have Off:hit x 76041%num=false.
   { have [U _]:=CSRPortUnitRetire.CSRPortUnitRetire.front snap.
     have [a A]:=bit _ (w8409 snap). have [b B]:=bit _ (w8351 snap).
     unfold hit,lane_store. unfold lane_store in Unit.
     rewrite U Unit A B. by case: a A;case: b B. }
   have No:hit x 78529%num=false.
   { unfold hit. rewrite (g78529 v) /hit (g79255 v) /hit (g79257 v) Off. reflexivity. }
   have Z:hit x 79019%num=false by rewrite /hit (g79019 v) No.
   by rewrite (g79235 v) Z.
Qed.
End Pair.
Print Assumptions hold.
End RFJointHitSatp.
