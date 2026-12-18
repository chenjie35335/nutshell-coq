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
From NutFixed Require Import CSRPortPhysical CSRPortData CSRPortStored
 CSRPortPCEpcAnchor CSRPortPCEpcTarget.
Module CSRPortPCEpcRule.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows
 ActualFlatEdgeView ActualRegisterLane CSRPortPCResolved.CSRPortPCResolved
 CSRPortIFUActualChoice.CSRPortIFUActualChoice CSRPortPCSumWidth.CSRPortPCSumWidth
 CSRPortPCIBFPorts.CSRPortPCIBFPorts CSRPortPCEpcAnchor.CSRPortPCEpcAnchor
 CSRPortPCEpcTarget.CSRPortPCEpcTarget CSRPortPCObserved.CSRPortPCObserved.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Definition returning x u super:=
 flag x 76463%num=false /\ is_zero (Store.acc 78351%num x)=true /\
 is_zero (Store.acc 77895%num x)=true /\ is_zero (Store.acc 78459%num x)=false /\
 is_zero (Store.acc 19315%num u)=true /\ is_zero (Store.acc 19530%num u)=true /\
 enabled x super /\ selected u super.
Lemma alias x b:CSRPortData.CSRPortData.read x (CSRPortPhysical.CSRPortPhysical.register (source b))=low 64 (epc x b).
Proof. rewrite /CSRPortData.CSRPortData.read /CSRPortData.CSRPortData.norm fit_uint_low. by destruct b. Qed.
Section Edges.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x:=(lane_store v).
Local Notation z:=(lane_store u).
Theorem precise super:
 R.eval_module choices p2 1 [::lo_module_0] 0%num [::] s1 i2 false=Some s2 ->
 returning x z super -> CSRPortData.CSRPortData.active x 76042%num=false ->
 CSRPortStored.CSRPortStored.prior (source super) p1 (Some s0) s1 ->
 (step x z <-> canonical (low 64 (epc x super))).
Proof.
 move=> Eval [Fence [Sat [Trap [Return [NoTrap [Jump [Enabled Selected]]]]]]] Warm Prior.
 have Pair:=paired v w u super Eval Selected Warm Prior.
 have E:Store.acc 78442%num x=low 39 (epc x super):=
    CSRPortPCEpcTarget.CSRPortPCEpcTarget.actual (ActualEdgeSnapshot.snap v) super Enabled.
 rewrite /step NoTrap Jump Pair (alias x super) (CSRPortIFUActualChoice.CSRPortIFUActualChoice.actual v)
 /CSRPortIFUActualChoice.CSRPortIFUActualChoice.address Fence Sat Trap Return E
 /canonical /put
 !(fit_uint_low 39) (low_low _ (leqnn 39)) (low_low _ (Logic.eq_refl true:39<=64)).
 reflexivity.
Qed.
End Edges.
Print Assumptions precise.
End CSRPortPCEpcRule.
