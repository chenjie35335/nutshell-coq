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
From NutFixed Require Import RFPortForwardBank ForwardNodes.
From NutFixed Require Import RFPortJointBus RFPortJointImmValue RFPortJointImmPacket.
From NutFixed Require RFPortCSRRight RFPortCSRInputs CSRPortDecoderPaths CSRPortOpcode
 CSRPortQueueRead CSRPortQueuePush CSRPortQueueOrigin.
From NutFixed Require Import RFPortJointImmOwner RFPortLoadHistoryIssue RFPortLoadHistoryOffset
 RFPortLoadReference RFPortLoadHistoryLow RFPortJointOperands RFPortJointCycle RFPortLoadISAName.
From NutFixed Require Import RFPortJointLoadIssue.
Module RFJointLoadBase.
Import RFJointLoadIssue.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Theorem derived old (Valid:RFJoint.proved old) choices init start xs final u w newer x older op :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs final (u::w::newer++x::older) ->
 RFJointCycle.all_before old (w::newer++x::older) ->
 normal op -> RFJointOperands.issued false u w newer x older -> low 3 (Store.acc 7570%num x)=low 3 (Store.acc 52564%num u) ->
 Store.acc 80153%num x=zeros 3 -> RFLoadLow.operands op u x.
Proof.
 move=> Init Log Earlier Normal Acc Off Idle.
 have L:Store.acc 30773%num u=Store.acc 76117%num x:=
   RFJointOperands.operand _ Valid _ _ _ _ _ _ _ _ _ _ false false Init Log Earlier Acc.
 have [p [s [i [v [_ [_ [st [te [Snap U]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [px [sx AtX]]:=RFProduct.suffix _ _ _ _ _ Log (u::w::newer) (x::older) Logic.eq_refl.
 have [a [b [c [vx [_ [_ [r [t [VX X1]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ AtX.
 have Cut:=RFJointBus.value VX false false. cbn zeta in Cut. rewrite X1 in Cut.
 change (Store.acc 76117%num x=low 64 (Store.acc 8356%num x)) in Cut.
 have W:=path_value VX _ _ _ _ RFLoadIssue.left. rewrite X1 in W.
 have B:=read Snap op Normal. rewrite U in B.
 split;first exact Idle. split;last exact Off.
 by rewrite B L Cut W !RFLoadOffset.T.fit_uint_low !(low_low _ (Logic.eq_refl true : 3<=64)).
Qed.
Print Assumptions derived.
End RFJointLoadBase.
