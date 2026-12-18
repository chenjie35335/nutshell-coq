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
From NutFixed Require Import TLBExecution ActualEdgeSnapshot RFPortObservation RFPortProduct
 RFPortJointFlushLine PCPortReference EventPortCommitRegisters CSRPortCommitReady CSRPortResetWarm
 CSRPortPCFlush CSRPortPCPulse CSRPortPCResolved CSRPortPCAdjacency CSRPortPCResolved77 CSRPortPCResolvedViews
 CSRPortPCProtocol CSRPortPCEntry CSRPortPCRedirect.
From NutFixed Require Import CSRPortPCObserved CSRPortPCFuture.
From NutFixed Require Import CSRPortIFUReadyEven CSRPortPCObservedFuture.
From NutFixed Require Import CSRPortIFUFutureEven CSRPortIFUQueueEven CSRPortIFUJumpTarget CSRPortPCIBFPorts.
From NutFixed Require Import CSRPortPCTrapRule CSRPortPCTrapAnchor CSRPortPCTrapStored
 CSRPortPCTrapTarget CSRPortPCTrapReference CSRPortPCTrapObserved CSRPortPCMtvec CSRPortPCSumWidth
 CSRPortStored CSRPortData CSRPortPhysical CSRPortAnchors.
Module CSRPortPCTrapMatch.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCPulse.CSRPortPCPulse CSRPortPCAdjacency.CSRPortPCAdjacency
 CSRPortPCEntry.CSRPortPCEntry CSRPortPCFuture.CSRPortPCFuture CSRPortPCObserved.CSRPortPCObserved
 CSRPortPCTrapTarget.CSRPortPCTrapTarget CSRPortPCTrapReference.CSRPortPCTrapReference
 CSRPortPCTrapStored.CSRPortPCTrapStored CSRPortPCTrapRule.CSRPortPCTrapRule
 CSRPortPCSumWidth.CSRPortPCSumWidth.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition anchor x p1 s0 s1:=
 if is_zero (Store.acc 77999%num x)
 then CSRPortStored.CSRPortStored.prior CSRPortPhysical.CSRPortPhysical.RMtvec p1 (Some s0) s1 /\
   CSRPortData.CSRPortData.active x 76042%num=false
 else CSRPortAnchors.CSRPortAnchors.prior p1 s0 s1.
Definition limits u:=
 (is_zero (Store.acc 19152%num u)=false -> nth false (Store.acc 19460%num u) 1=false) /\
 canonical (low 64 (reference u)).
Lemma second a:nth false (low 39 a) 1=nth false a 1.
Proof. destruct a as [|b [|c t]];reflexivity. Qed.
Lemma bounds x u:
 low 39 (vector x)=low 39 (reference u) ->
 lsb (vector x)=false ->nth false (Store.acc 19340%num u) 1=false ->
 (low 2 (vector x)=zeros 2 /\ canonical (low 64 (reference u)) <-> limits u).
Proof.
 move=> Link Odd M.
 have Both:=f_equal (fun a=>nth false a 1) Link.
 cbn beta in Both. rewrite !second in Both.
 rewrite (CSRPortPCTrapObserved.CSRPortPCTrapObserved.clear _ Odd) Both /limits /reference.
 case:(is_zero (Store.acc 19152%num u));split;move=> [A B].
 - split;last exact B. by move=> E;discriminate.
 - exact (conj M B).
 - split;last exact B. by move=> _.
 exact (conj (A Logic.eq_refl) B).
Qed.
Section Edges.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x:=(lane_store v).
Local Notation z:=(lane_store u).
Theorem criterion inputs result start xs past:
 generated_lo_run choices inputs=Some result ->issued choices inputs ->
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start xs s2 (z::lane_store w::x::past) ->
 fires (lane_store w)=true ->later choices inputs start (z::lane_store w::x::past) ->
 R.eval_module choices p2 1 [::lo_module_0] 0%num [::] s1 i2 false=Some s2 ->
 selected x z ->delegated x z ->anchor x p1 s0 s1 ->
 (step x z <-> limits z).
Proof.
 move=> Run Issue Init Log Fire Later WB Sel Same Prior.
 have Link:=CSRPortPCTrapAnchor.CSRPortPCTrapAnchor.actual v w u WB Same Prior.
 have Bit:=CSRPortPCTrapObserved.CSRPortPCTrapObserved.actual _ _ _ _ _ _ _ _ _ _ Run Issue Init Log Fire Later
   (proj1 Sel) (proj1 (proj2 Sel)) (proj1 (proj2 (proj2 Sel))).
 have M:=CSRPortPCMtvec.CSRPortPCMtvec.actual _ _ _ _ _ _ _ Init Log.
 rewrite (precise v u Sel Link). exact (bounds _ _ Link Bit M).
Qed.
End Edges.
Print Assumptions criterion.
End CSRPortPCTrapMatch.
