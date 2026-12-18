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
From NutFixed Require Import CSRPortPCFIFO ActualEdgeSnapshot CSRPortPCIntake CSRPortIFUIndexSource
 CSRPortIFUIndexEmit CSRPortIFUIndexWord CSRPortPCIBFForecast CSRPortPCIBFPorts.
Module CSRPortIFUIndexReplay.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFObservation RFJointPCFetch
 DUTFrontendPipelineHistory.DUTFrontendPipelineHistory CSRPortIFUIndexSource.CSRPortIFUIndexSource
 CSRPortPCIBFForecast.CSRPortPCIBFForecast CSRPortPCIBFPorts.CSRPortPCIBFPorts.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Definition driven s:=
 Store.acc 82687%num s=[::expect s;false;false;false] /\
 extract 1 0 (C.fit (Fuint 64) (Store.acc 82681%num s))=extract 1 0 (Store.acc 86768%num s) /\
 put (Store.acc 86766%num s)=Store.acc 86766%num s /\
 put (Store.acc 86767%num s)=Store.acc 86767%num s.
Theorem edge {choices phase states sample final} (v:edge_view choices phase states sample final):
 is_zero (Store.acc 82722%num (lane_store v))=true -> driven (lane_store v).
Proof.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 move=> Raw. unfold lane_store in Raw |- *.
 rewrite (CSRPortPCIntake.CSRPortPCIntake.cleared Snap) in Raw.
 have Clean:CSRPortPCFIFO.CSRPortPCFIFO.clear (C.current_values (view_state v))=false
  by move:Raw;case:(CSRPortPCFIFO.CSRPortPCFIFO.clear _).
 split;first exact (CSRPortIFUIndexEmit.CSRPortIFUIndexEmit.emit v Clean).
 split;first exact (CSRPortIFUIndexWord.CSRPortIFUIndexWord.word v).
 split.
 - by rewrite (proj2 (predicted Snap Clean)) /put ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 - by rewrite (proj2 (current Snap Clean)) /put ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem issued choices initial past n src :
 walk past=Some (n,src) ->
 forall xs states, logged choices initial xs states past -> driven src.
Proof.
 induction past as [|s ss IH];first discriminate.
 cbn [walk]. rewrite /advance.
 case E:(is_zero (Store.acc 1343%num s) && is_zero (Store.acc 82722%num s));last discriminate.
 case:(is_zero (Store.acc 82683%num s)).
 - case:(is_zero (Store.acc 82725%num s));last discriminate.
   move=> At xs states Log. have [p [st [i [v [Tail _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
   exact (IH At _ _ Tail).
 move=> At xs states Log. have [p [st [i [v [Tail [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 injection At as A B. subst src. subst s. exact (edge v (proj2 (andP E))).
Qed.
Print Assumptions issued.
End CSRPortIFUIndexReplay.
