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
From NutFixed Require Import CSRPortIFUFlagTypes CSRPortIFUJumpTypes CSRPortIFUFlags.
From NutFixed Require Import CSRPortIFUSatpVector CSRPortPCIBFPorts CSRPortPCIBFForecast.
From NutFixed Require Import CSRPortIFUSatpAdvance CSRPortIFUResolvedChoice CSRPortPCRedirect CSRPortPCResolved CSRPortIFURedirectCause.
From NutFixed Require Import CSRPortIFUSatpChoice CSRPortIFUBranchAdvance CSRPortIFUBranchDecision CSRPortIFUBranchNext.
From NutFixed Require Import CSRPortIFUActualChoice CSRPortIFUResolvedFU CSRPortUnitRetire CSRPortIFUFlags ActualEdgeSnapshot.
From NutFixed Require Import CSRPortIFUExecUnit CSRPortIFUTarget CSRPortIFUJumpAdder CSRPortIFUJumpGate.
Module CSRPortIFUJumpTarget.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortIFUActualChoice.CSRPortIFUActualChoice CSRPortPCResolved.CSRPortPCResolved
 CSRPortPCIBFPorts.CSRPortPCIBFPorts.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition coded (s:Store.t):=let op:=C.fit (Fuint 7) (Store.acc 8366%num s) in
 NBitsDef.extract 3 3 op=[::true] /\ NBitsDef.extract 4 4 op=[::true] /\ NBitsDef.extract 6 6 op=[::true].
Definition sum (s:Store.t):=LoFirrtl.addB_ext (Store.acc 76117%num s) (Store.acc 76116%num s).
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Theorem jump:
 Store.acc 8367%num x=zeros 3 ->
 Store.acc 8409%num x=[::true] -> Store.acc 8351%num x=[::false] -> coded x ->
 CSRPortPCRedirect.CSRPortPCRedirect.execute x=
 pc (if ~~is_zero (Store.acc 77895%num x) then put (Store.acc 78443%num x)
   else put (sum x)).
Proof.
 move=> U Live Clean [J [G Add]].
 have [Fence [Arm [Sat Ret]]]:=CSRPortIFUExecUnit.CSRPortIFUExecUnit.dispatch v U Live Clean.
 have [B A]:=CSRPortIFUJumpGate.CSRPortIFUJumpGate.tags v true true J G.
 have Route:=path_value (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v) _ _ _ _ CSRPortIFUJumpGate.CSRPortIFUJumpGate.p76115.
 have Top:NBitsDef.extract 6 6 (Store.acc 76115%num x)=[::true].
 { unfold lane_store. by rewrite Route. }
 have S:=CSRPortIFUJumpAdder.CSRPortIFUJumpAdder.actual_adder v Top.
 have T:=CSRPortIFUTarget.CSRPortIFUTarget.target v.
 rewrite B S in T.
 change (Store.acc 80789%num x=low 39 (sum x)) in T.
 have Fall:flag x 80819%num=false by rewrite /flag B.
 have Valid:flag x 76119%num && flag x 80852%num=true by rewrite /flag Arm A.
 have Off:flag x 76463%num=false by rewrite /flag Fence.
 have E:=actual v.
 change (CSRPortPCRedirect.CSRPortPCRedirect.execute x=pc (address x)) in E.
 rewrite E /address Off Sat Ret /alu Valid Fall andbF T.
 by rewrite /put !fit_uint_low (low_low _ (leqnn 39)).
Qed.
End Edge.
Print Assumptions jump.
End CSRPortIFUJumpTarget.
