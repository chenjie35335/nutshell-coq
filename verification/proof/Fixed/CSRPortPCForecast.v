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
 DUTFrontendPipelineHistory FrontendPCTransport CSRPortPCForecastTransport.
Module CSRPortPCForecast.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFObservation RFJointPCFetch
 DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp R.eval_module.
Definition future (s:Store.t) (entry:origin) :=
 forall n packet,entry=Some(n,packet) ->
 Store.acc 81523%num s=C.fit (Fuint 39) (Store.acc 86766%num packet).
Theorem forecast choices initial past :
 forall xs states phase sample final (v:edge_view choices phase states sample final),
 logged choices initial xs states past ->
 future (lane_store v) (walk past).
Proof.
 induction past as [|s ss IH];move=> xs states phase sample final v Log.
 - by move=> n src.
 - have [prefix [pre [i [w [Tail [Val _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
   subst s. have Prior:=IH _ _ _ _ _ w Tail.
   move=> n src. cbn [walk]. rewrite /advance.
   case:(is_zero (Store.acc 1343%num (lane_store w)) && is_zero (Store.acc 82722%num (lane_store w)));last discriminate.
   rewrite (CSRPortPCForecastTransport.CSRPortPCForecastTransport.actual_two_views _ _ _ _ _ _ _ _ w v).
   case:(is_zero (Store.acc 82683%num (lane_store w))).
   + case:(is_zero _);last discriminate.
     move=> At. by rewrite (Prior n src At) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
   + move=> At. injection At as H J. subst n src.
     by rewrite (CSRPortPCForecastTransport.CSRPortPCForecastTransport.ibf_output_pc w) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Print Assumptions forecast.
End CSRPortPCForecast.
