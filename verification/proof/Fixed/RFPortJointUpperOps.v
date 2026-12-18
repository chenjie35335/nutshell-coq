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
From NutFixed Require Import RFPortShift RFPortCompare RFPortJointMultiply.
From NutFixed Require Import RFPortJointDynamic RFPortJointMixed RFPortJointWordReads RFPortJointRegister
 RFPortJointImmOwner RFPortALUWord RFPortJointRouted.
From NutFixed Require Import RFPortJointPCSource RFPortJointFormatOwner RFPortJointLiteral RFPortJointFormat
 RFPortJointI RFPortJointMixed RFPortLink RFPortJointWide.
Module RFJointUpperOps.
Import RFWriteback RFLaneEvent RFCommit RFCapture.
Module U:=RFUpper.
Module Y:=RFJointFormat.
Module L:=RFJointLiteral.
Module I:=RFJointFormatOwner.
Module O:=RFJointOperands.
Definition format k:=match k with U.CLI=>Y.LI|_=>Y.Upper end.
Definition head k w newer x older:=match k with
 | U.CLI | U.LUI=>O.access 0 false w newer x older
 | U.AUIPC=>RFJointPCSource.tracked w (newer++x::older) older
 | U.CMV=>False end.
Inductive accepts e u w past : Prop :=
 | commit k x newer older :
   selected e u=Some (U.output k) -> wrote (index e) w=true ->
   past=newer++x::older -> owner past=Some x ->
   Store.acc 8279%num w=from_nat 3 0 -> Store.acc 76115%num x=from_nat 7 64 ->
   head k w newer x older -> I.source (format k) u older ->
   L.selected u (format k) 52564%num -> accepts e u w past.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module lanes.
Theorem policy:RFJointDynamic.realizes accepts RFIntegerEffects.rules.
Proof.
 move=> old Valid choices init start xs final u w past Init Log Earlier e
   [k x newer older Sel Hit Hist Own FU Code Head Issue Read].
 subst past.
 have Left:Store.acc 76117%num x=U.lhs k u.
 { destruct k; first exact (O.bus _ _ _ _ _ _ _ _ _ _ false false 0 Init Log Head).
   - exact (O.bus _ _ _ _ _ _ _ _ _ _ false false 0 Init Log Head).
   - exact (False_ind _ Head).
   - exact (RFJointPCSource.left _ _ _ _ _ _ _ _ _ Log Head). }
 have [Right _]:=I.actual _ _ _ _ _ _ _ _ _ _ _ Init Log Issue.
 have Size:=I.size_word _ _ _ Issue.
 have [pp [sp [ip [u1 [_ [_ [stp [te1 [Snap Eq1]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have Ref:=L.actual Snap (format k) 52564%num ltac:(by rewrite Eq1) ltac:(by rewrite Eq1).
 rewrite Eq1 in Ref. rewrite -Ref in Right.
 have EqA:=RFJointI.alias Snap. rewrite Eq1 O.T.fit_uint_low in EqA.
 do 6 left. right. apply (U.commit _ _ _ _ k x Sel Hit Own FU Code). left. split; first exact Left.
 destruct k;first exact Right.
 - exact Right.
 - exact (False_ind _ Head).
 - exact (Logic.eq_trans Right EqA).
Qed.
Print Assumptions policy.
End RFJointUpperOps.
