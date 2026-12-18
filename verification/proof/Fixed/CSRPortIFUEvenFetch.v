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
From NutFixed Require Import TLBExecution RFPortObservation RFPortProduct RFPortJointPCFetch
 DUTFrontendPipelineHistory FrontendPCTransport CSRPortPCBrIdxStore CSRPortPCBrIdxCapture.
From NutFixed Require Import CSRPortPCFIFO ActualEdgeSnapshot CSRPortPCIntake CSRPortPCIBFEvenHistory CSRPortPCProtocol CSRPortPCClock.
Module CSRPortIFUEvenFetch.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFObservation RFJointPCFetch
 DUTFrontendPipelineHistory.DUTFrontendPipelineHistory LoRunPrefixSamples.LoRunPrefixSamples
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortPCIntake.CSRPortPCIntake
 CSRPortPCFIFO.CSRPortPCFIFO.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Theorem issued choices inputs result start past n src:
 generated_lo_run choices inputs=Some result ->
 ProtocolRun.initial_run choices inputs start ->
 RFJointPCFetch.walk past=Some (n,src) ->
 forall xs states rest, samples inputs=cat xs rest ->
 logged choices start xs states past -> lsb (Store.acc 86767%num src)=false.
Proof.
 move=> Run Init. induction past as [|s ss IH];first discriminate.
 cbn [RFJointPCFetch.walk]. rewrite /DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.advance.
 case E:(is_zero (Store.acc 1343%num s) && is_zero (Store.acc 82722%num s));last discriminate.
 case On:(is_zero (Store.acc 82683%num s)).
 - case:(is_zero (Store.acc 82725%num s));last discriminate.
   move=> At xs states rest Split Log.
   have [p [st [i [v [Tail [Eq [Cut _]]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Log.
   have Cut0:samples inputs=cat p (i::rest) by rewrite Split Cut -cats1 -catA. exact (IH At _ _ _ Cut0 Tail).
 move=> At xs states rest Split Log.
 have [p [st [i [v [Tail [Eq [Cut Eval]]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Log.
 have Cut0:samples inputs=cat p (i::rest) by rewrite Split Cut -cats1 -catA.
 have Reset:=CSRPortPCClock.CSRPortPCClock.reset v _ _ _ _ Run Cut0 Eval.
 injection At as A B. subst src. subst s.
 have [Low Clean]:=andP E.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 unfold lane_store in Low,Clean,Reset.
 rewrite (cleared Snap) in Clean.
 rewrite (path_value Snap _ _ _ _ p1343) in Low.
 apply (CSRPortPCIBFEvenHistory.CSRPortPCIBFEvenHistory.aligned _ _ _ Run _ _ _ _ _ _ Init Split Log).
 - unfold lane_store,cold. rewrite Reset in Low. rewrite Reset. by move:Low;case:(size p==0).
 - unfold lane_store. by move:Clean;case:(clear _).
 - exact (negbT On).
Qed.
Print Assumptions issued.
End CSRPortIFUEvenFetch.
