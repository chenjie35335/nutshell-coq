From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import ForwardNodes RFPortJointBits RFPortJointFlushLine CSRPortFrontendRoute CSRPortPCFlush.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortIFUTagTypes CSRPortIFUCacheTypes IBF91Cone CSRPortPCFetchFrontier.
From NutFixed Require Import CSRPortIFUReadyTypes.
From NutFixed Require Import CSRPortIFUFlagTypes CSRPortIFUBranchSteps CSRPortPCIBFForecast CSRPortPCIBFPorts.
From NutFixed Require Import CSRPortIFUBranchAdvance EventPortSignals EventPortDelay PCPortReference.
From NutFixed Require Import CSRPortPCResolved CSRPortPCResolvedViews CSRPortPCSumWidth CSRPortPCActualSize
 RFPortObservation CSRPortPCProtocol CSRPortPCBrIdxLink CSRPortPCBrIdxActual CSRPortIFUActualChoice
 CSRPortPCRedirect CSRPortPCObserved.
From NutFixed Require Import CSRPortPCTrapTarget CSRPortPCTrapReference CSRPortPCTrapMath EventPortSources.
Module CSRPortPCTrapRule.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows
 ActualFlatEdgeView ActualRegisterLane CSRPortPCResolved.CSRPortPCResolved
 CSRPortIFUActualChoice.CSRPortIFUActualChoice CSRPortPCSumWidth.CSRPortPCSumWidth
 CSRPortPCIBFPorts.CSRPortPCIBFPorts CSRPortPCTrapMath.CSRPortPCTrapMath
 CSRPortPCTrapReference.CSRPortPCTrapReference CSRPortPCTrapTarget.CSRPortPCTrapTarget
 CSRPortPCObserved.CSRPortPCObserved.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Definition selected x u:=
 flag x 76463%num=false /\ is_zero (Store.acc 78351%num x)=true /\
 is_zero (Store.acc 77895%num x)=false /\ is_zero (Store.acc 19315%num u)=false /\
 EventPortSources.EventPortSources.destination u.
Section Pair.
Context {choices p0 p2 older i0 s0 i2 s1 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p2 s1 i2 s2).
Local Notation x:=(lane_store v).
Local Notation u:=(lane_store w).
Theorem computed_step:selected x u ->
 (step x u <-> stripped (reference u)=pc (low 39 (vector x))).
Proof.
 move=> [Fence [Sat [Trap [Ref Dest]]]].
 rewrite /step Ref (CSRPortIFUActualChoice.CSRPortIFUActualChoice.actual v)
 /CSRPortIFUActualChoice.CSRPortIFUActualChoice.address Fence Sat Trap.
 have A:=CSRPortPCTrapTarget.CSRPortPCTrapTarget.computed (ActualEdgeSnapshot.snap v).
 have B:=CSRPortPCTrapReference.CSRPortPCTrapReference.computed (ActualEdgeSnapshot.snap w) Dest.
 unfold lane_store. by rewrite B A /put !(fit_uint_low 39) !(low_low _ (leqnn 39)).
Qed.
Theorem necessary:selected x u ->step x u ->low 2 (vector x)=zeros 2.
Proof. move=> Sel Eq. exact (CSRPortPCTrapMath.CSRPortPCTrapMath.mode _ _ (proj1 (computed_step Sel) Eq)). Qed.
Theorem precise:selected x u ->
 low 39 (vector x)=low 39 (reference u) ->
 (step x u <-> low 2 (vector x)=zeros 2 /\ canonical (low 64 (reference u))).
Proof. move=> Sel Both. rewrite (computed_step Sel). exact (criterion _ _ Both). Qed.
End Pair.
Print Assumptions necessary.
Print Assumptions precise.
End CSRPortPCTrapRule.
