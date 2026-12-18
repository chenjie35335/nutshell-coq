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
Module CSRPortPCBrIdxFront.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFObservation RFJointPCFetch
 DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp R.eval_module.
Definition future (s:Store.t) (entry:origin) :=
 forall n packet,entry=Some(n,packet) ->
 Store.acc 3354%num s=C.fit (Fuint 4) (Store.acc 82687%num packet).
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
   have P:=CSRPortPCBrIdxCapture.CSRPortPCBrIdxCapture.step w v CSRPortPCBrIdxStore.CSRPortPCBrIdxStore.Front.
   change (Store.acc 3354%num (lane_store v)=
      if is_zero (Store.acc 82683%num (lane_store w)) then Store.acc 3354%num (lane_store w)
      else C.fit (Fuint 4) (Store.acc 82687%num (lane_store w))) in P.
   rewrite P.
   case:(is_zero (Store.acc 82683%num (lane_store w))).
   + case:(is_zero _);last discriminate.
     move=> At. exact (Prior n src At).
   + move=> At. injection At as H J. subst n src.
     reflexivity.
Qed.
Print Assumptions forecast.
End CSRPortPCBrIdxFront.
