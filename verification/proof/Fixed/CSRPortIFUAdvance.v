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
From NutFixed Require Import CSRPortPCIntakeSpan CSRPortPCResolved CSRPortPCIBFMode CSRPortPCIBFPorts CSRPortPCFIFO
 CSRPortPCIBFPhase CSRPortPCIBFPulse CSRPortPCIBFGo CSRPortPCIBFStep CSRPortPCIntake.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortIFUOffsets CSRPortIFURequests
 CSRPortIFUCursor CSRPortPCFetchFrontier CSRPortIFUPull CSRPortPCIBFBridge.
From NutFixed Require Import CSRPortIFUAlignment CSRPortIFUGoCases CSRPortIFUAddress
 CSRPortPCIBFResult CSRPortPCIBFForecast CSRPortPCIBFOffset.
From NutFixed Require Import CSRPortIFUBoundaryFacts CSRPortPCIBFRegister IBF91Cone RFPortJointBits.
From NutFixed Require Import CSRPortIFULower CSRPortPCChoice.
Module CSRPortIFUAdvance.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import CheckerRows.CheckerRows ActualRegisterLane ActualFlatEdgeView
 CSRPortPCIBFPulse.CSRPortPCIBFPulse CSRPortPCIBFGo.CSRPortPCIBFGo
 CSRPortPCIBFMode.CSRPortPCIBFMode CSRPortPCIBFOffset.CSRPortPCIBFOffset
 CSRPortIFULower.CSRPortIFULower.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Definition shape q d:=
 (q=[::false;false;false] /\ d=two) \/ (q=four /\ d=six) \/ (q=two /\ d=six).
Lemma kind a b c r u v:
 ~~a && (if b then ~~c && ~~r && ~~v else r && ~~u)=true ->
 shape [::a;b;c] (C.fit (Fuint 3)
   (L.addB_ext [::a;b;c] (if is_zero [::r] then [::false;false;true] else two))).
Proof.
 destruct a,b,c,r,u,v;move=> X;try discriminate X;
 first [left;split;reflexivity|right;left;split;reflexivity|right;right;split;reflexivity].
Qed.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Definition used m:=if m is Idle then NBitsDef.extract 2 0 (Store.acc 81781%num x)
 else C.fit (Fuint 3) (Store.acc 86760%num x).
Lemma offset_at m:Store.acc 86762%num x=code m ->Store.acc 86874%num x=used m.
Proof.
 move=> Mode. have T:=CSRPortIFUGoCases.CSRPortIFUGoCases.offset_source v m Mode.
 unfold used,lane_store. rewrite (proj2 (effective snap)) /offset /CSRPortPCChoice.CSRPortPCChoice.pick T.
 destruct m;try reflexivity. rewrite fit_uint_low. have W:size (NBitsDef.extract 2 0 (Store.acc 81781%num (C.current_values (view_state v))))= 3 by rewrite size_extract. by rewrite -W low_size.
Qed.
Theorem classified m:Store.acc 86762%num x=code m ->more x=true ->
 shape (used m) (C.fit (Fuint 3) (advance x)).
Proof.
 move=> Mode More.
 have [a [b [c [r [u [w [j [t [A [R [_ [_ [M _]]]]]]]]]]]]]:=
   CSRPortIFUBoundaryFacts.CSRPortIFUBoundaryFacts.actual v.
 have B:=proj2 (andP More). rewrite M in B.
 rewrite -(offset_at _ Mode). unfold lane_store in A,R |- *.
 rewrite /advance -(proj2 (effective snap)) /CSRPortPCChoice.CSRPortPCChoice.pick A R.
 exact (kind a b c r u w B).
Qed.
End Edge.
Print Assumptions classified.
End CSRPortIFUAdvance.
