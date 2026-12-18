From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import CSRPortData CSRPortDecode TLBExecution ActualEdgeSnapshot
 CSRPortModeTime CSRPortTrapPC RFPortRun RFPortObservation.
From NutFixed Require Import RFPortJointPC PCPortQueue CommitPCContract WBUPCContract RFPortProduct CSRPortPCResolved.
From NutFixed Require Import CSRPortPCResolvedViews RFPortJointPCOrigin RFPortJointPCTransport RFPortCSRHistory.
Module CSRPortPCJumpLeft.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ActualFlatEdgeView ActualRegisterLane CSRPortPCResolved.CSRPortPCResolved.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition from_pc past:=forall issue, RFCSRIssue.issued past=Some issue ->
 Store.acc 8503%num issue=[::true].
Theorem aligned choices init start xs states u w x past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs states (u::w::x::past) ->ordered (w::x::past) ->
 is_zero (Store.acc 11610%num u)=false ->
 Store.acc 8408%num x<>zeros 64 ->from_pc past ->
 Store.acc 19147%num u=Store.acc 76117%num x.
Proof.
 move=> Init Log Prior Live NZ PC.
 have [issue [f [pkt [n [src [[Sel _] [A [_ [_ B]]]]]]]]]:=
   RFJointPCTransport.transport _ _ _ _ _ _ _ _ _ Init Log Live NZ.
 have Alias:=proj2 (CSRPortPCResolvedViews.CSRPortPCResolvedViews.aligned _ _ _ _ _ _ _ Log Prior).
 have [p [prev [i [uv [_ [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have D:Store.acc 19147%num u=C.fit (Fuint 64) (Store.acc 11601%num u).
 { rewrite U. exact (path_value (ActualEdgeSnapshot.snap uv) _ _ _ _ RFJointPC.ref_path). }
 by rewrite D -Alias A (B (PC _ Sel)) fit_uint_low.
Qed.
Print Assumptions aligned.
End CSRPortPCJumpLeft.
