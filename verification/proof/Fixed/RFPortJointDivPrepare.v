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
From NutFixed Require Import RFPortForwardOperands RFPortForwardHazard RFPortForwardIssue RFPortForwardLedger RFPortForwardSchedule RFPortCSRHistory.
From NutFixed Require Import RFPortJointReads RFPortForwardBank ForwardNodes.
From NutFixed Require Import RFPortJointOperands RFPortJointCycle RFPortDivUnsigned RFPortMulMore RFPortIntegerEffects.
From NutFixed Require Import RFPortJointDividerRequest RFPortJointDividerFormat RFPortJointUnsignedOwner
 RFPortDivider RFPortDivUnsignedWord RFPortSignedDIV RFPortSignedREM RFPortSignedWord RFPortJointRegister.
From NutFixed Require Import RFPortJointDivide RFPortJointDividerClock RFPortJointMultiply RFPortJointRegisterHeld RFPortJointRegisterTags RFPortJointRegisterKind.
From NutFixed Require Import RFPortJointDivSkipBound RFPortJointDivCount RFPortJointDivLedger.
From NutFixed Require Import RFPortSignedOwner RFPortSignedWordOwner.
Module RFJointDivPrepare.
Import RFJointDivSkipBound RFJointDivide.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module lanes.
Lemma cases k:
 if DUTDivideControl.signed (tag k)
 then List.In (tag k) [::4;6] \/ List.In (tag k) [::12;14]
 else List.In (tag k) [::5;7;13;15].
Proof. destruct k as [| |[]|[]|[]];vm_compute;tauto. Qed.
Section Edges.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store w).
Theorem scheduled k u z:
 RFJointDivLedger.launch x ->
 Store.acc 76045%num x=from_nat 7 (tag k) ->
 RFJointDividerRequest.inputs (tag k) u x ->
 RFJointDividerRequest.inputs (tag k) u y ->
 RFJointDivLedger.controls false z -> RFJointDivLedger.amount y z ->
 size (Store.acc 79712%num z) = 6 ->
 setup k u (RFJointDivCount.count z) z.
Proof.
 move=> [Fire Held] Code Data [_ Same] Shift Amt W.
 have Launched:is_zero (Store.acc 79738%num x)=false by rewrite Fire.
 have Bounds:=proj1 (RFJointDivCount.limits _ W).
 have In:=cases k. unfold setup.
 set a:=RFJointDividerRequest.lhs (tag k) u.
 set b:=RFJointDividerRequest.rhs (tag k) u.
 have Pair:Store.acc 79605%num x=a /\ Store.acc 79603%num x=b:=Data.
 case E:(DUTDivideControl.signed (tag k)) in In |- *.
 - have Capture:RFSignedOwner.saved a b y.
   { case:In=> D.
     - exact (RFSignedOwner.capture v w a b (conj Launched (conj (ex_intro _ (tag k) (conj D Code)) Pair))).
     - exact (RFSignedWordOwner.capture v w a b (conj Launched (conj (ex_intro _ (tag k) (conj D Code)) Pair))). }
   have [A [B [_ [_ [Q P]]]]]:=Capture.
   have Zero:to_Zpos (absB b)=0%Z <-> Store.acc 79603%num y=zeros 64 by rewrite Same;exact (abs_zero b B).
   have WidthA:size (absB a)=64 by rewrite size_absB A.
   have WidthB:size (absB b)=64 by rewrite size_absB B.
   exact (conj Shift (conj W (conj Logic.eq_refl (conj Bounds
     (RFJointDivSkipBound.actual w z _ _ Amt WidthA WidthB P Q Zero))))).
 - have Capture:=RFJointUnsignedOwner.capture v w a b
      (conj Launched (conj (ex_intro _ (tag k) (conj In Code)) Pair)).
   have [A [B [_ [_ [Q P]]]]]:=Capture.
   have Zero:to_Zpos b=0%Z <-> Store.acc 79603%num y=zeros 64 by rewrite Same;exact (plain_zero b B).
   exact (conj Shift (conj W (conj Logic.eq_refl (conj Bounds
     (RFJointDivSkipBound.actual w z _ _ Amt A B P Q Zero))))).
Qed.
End Edges.
Print Assumptions scheduled.
End RFJointDivPrepare.
