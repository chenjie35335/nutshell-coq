From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutFixed Require Import RFPortStorage RFPortIMC RFPortJoint RFPortPaired DUTAdd64Cone.
From NutFixed Require Import RFPortIntegerEffects.
From NutFixed Require Import RFPortJointDynamic RFPortJointPC RFPortLink PCPortHistory PCPortQueue.
Module RFJointLink.
Import RFWriteback RFLaneEvent RFCommit RFCapture.
Definition tracked w past x older :=
 exists f t j i pc, t<j /\ j<i /\ i<size older /\ PCPortHistory.PCPortHistory.canonical pc /\
 RFJointPC.cursor (w::past)=Some pc /\ RFJointPC.seen f t j i (size older) pc (x::older).
Inductive accepts e u w past : Prop :=
 | commit k x newer older :
   selected e u=Some (RFLink.output k) -> wrote (index e) w=true ->
   past=newer++x::older -> owner past=Some x ->
   Store.acc 8279%num w=from_nat 3 0 ->
   Store.acc 76115%num x=from_nat 7 (RFLink.tag k) ->
   Store.acc 80960%num x=[::RFLink.wide k] ->
   tracked w past x older -> accepts e u w past.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module lanes.
Theorem verified:RFJointDynamic.realizes accepts RFIntegerEffects.rules.
Proof.
 move=> old Valid choices init start xs final u w past Init Log Earlier e
    [k x newer older Sel Hit Hist Own FU Code Width [f [t [j [i [pc [TJ [JI [IM [Canonical [Cur Scan]]]]]]]]]]].
 have Ref:=RFJointPC.reference _ _ _ _ _ _ _ Log Cur.
 have [pre [prev Run]]:=RFProduct.suffix _ _ _ _ _ Log (u::w::newer) (x::older) ltac:(by rewrite Hist).
 have Front:=RFJointPC.execute f t j i (size older) pc TJ JI IM _ _ _ _ _ _ Run Scan Logic.eq_refl.
 do 7 left. right.
 apply (RFPaired.commit RFLink.output RFLink.tag RFLink.operands _ _ _ _ k x Sel Hit Own FU Code).
 split;last exact Width.
 rewrite Ref Front (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (proj1 Canonical)).
 exact (Logic.eq_sym (PCPortHistory.PCPortHistory.signed _ Canonical)).
Qed.
Print Assumptions verified.
End RFJointLink.
