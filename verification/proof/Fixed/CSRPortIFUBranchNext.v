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
From NutFixed Require Import CSRPortIFUFlagTypes CSRPortIFUBranchTypes.
From NutFixed Require Import CSRPortIFUBranchCompare CSRPortIFUBranchDecision.
Module CSRPortIFUBranchNext.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 CSRPortIFUBranchCompare.CSRPortIFUBranchCompare CSRPortIFUBranchDecision.CSRPortIFUBranchDecision.
Definition choose (s:Store.t):=
 if lsb (Store.acc 76460%num s) then C.fit (Fuint 39) (Store.acc 80782%num s) else Store.acc 8406%num s.
Lemma taken (p q:bits) (c:bool) :
 (if ~~c || (q != p) then q else p)=q.
Proof. case E:(q==p);first by rewrite (eqP E);case:c. by case:c. Qed.
Lemma fired (b:bool):lsb (C.fit (Fuint 1) [::b])=b.
Proof. by case:b. Qed.
Section Edge.
Context {choices phase states sample final} (v:edge_view choices phase states sample final).
Local Notation x:=(lane_store v).
Definition next:=
 if one v 76119%num && one v 80852%num then
   if fall v then
     if one v 80999%num then C.fit (Fuint 39) (Store.acc 80972%num x) else Store.acc 8406%num x
   else C.fit (Fuint 39) (Store.acc 80789%num x)
 else Store.acc 8406%num x.
Theorem derived:choose x=next.
Proof.
 have P:=path_value (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v) _ _ _ _ p76460.
 change (Store.acc 76460%num x=C.fit (Fuint 1) (Store.acc 80781%num x)) in P.
 have [M F]:=decision v.
 rewrite /choose /next P M fired /miss.
 case:(one v 76119%num && one v 80852%num);last reflexivity.
 rewrite andTb. case Ft:(fall v).
 - rewrite (address v) F Ft fit_idempotent. by case:(one v 80999%num).
 - have Test:one v 81001%num=(C.fit (Fuint 39) (Store.acc 80782%num x) != Store.acc 8406%num x).
   { by rewrite /one (compare v). }
   rewrite Test taken (address v) F Ft fit_idempotent. reflexivity.
Qed.
End Edge.
Print Assumptions derived.
End CSRPortIFUBranchNext.
