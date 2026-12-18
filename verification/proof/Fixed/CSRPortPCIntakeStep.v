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
From NutFixed Require Import TLBExecution ActualEdgeSnapshot RFPortObservation RFPortProduct RFPortJointPCFetch
 DUTFrontendPipelineHistory FrontendPCTransport CSRPortPCForecastTransport CSRPortPCForecast
 CSRPortPCIntake CSRPortPCIntakeSpan CSRPortPCSpan CSRPortPCFIFO.
Module CSRPortPCIntakeStep.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFObservation
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCSpan.CSRPortPCSpan
 CSRPortPCIntake.CSRPortPCIntake CSRPortPCIntakeSpan.CSRPortPCIntakeSpan.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp R.eval_module.
Lemma advance x past:
 Store.acc 1343%num x=[::cold x] -> Store.acc 82722%num x=[::clear x] ->
 Store.acc 82725%num x=[::push x] ->
 RFJointPCFetch.walk (x::past)=next x past (RFJointPCFetch.walk past).
Proof.
 move=> A B D. cbn [RFJointPCFetch.walk].
 rewrite /DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.advance /next /take_in A B D.
 by case:(cold x);case:(clear x);case:(push x);case:(is_zero (Store.acc 82683%num x)).
Qed.
Section Edge.
Context {choices phase states sample final} (v:edge_view choices phase states sample final).
Local Notation s:=(lane_store v).
Theorem step init start xs past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs states past ->
 Store.acc 2%num s=[::cold s] ->
 outputs s (RFJointPCFetch.walk past) /\
 RFJointPCFetch.walk (s::past)=next s past (RFJointPCFetch.walk past).
Proof.
 move=> Init Log Reset.
 have S0:=ActualEdgeSnapshot.snap v.
 have [[Valid _] A]:=RFJointPCFetch.replay _ _ _ _ Init _ _ _ _ _ v Log.
 have B:=CSRPortPCForecast.CSRPortPCForecast.forecast _ _ _ _ _ _ _ _ v Log.
 have [Consume Fire]:=consumed S0 _ Valid.
 split;last first.
 - apply advance;[|exact (cleared S0)|exact Consume].
   by rewrite (path_value S0 _ _ _ _ p1343) Reset;case:(cold s).
 case E:(RFJointPCFetch.walk past)=>[[k src]|].
 - have Live:=Valid. rewrite E in Live.
   split.
   + by rewrite /front (FrontendPCTransport.FrontendPCTransport.decoder_input_pc v) (A k src E) !fit_idempotent.
   split;last exact (ready_if S0 Live).
   by rewrite /predicted (CSRPortPCForecastTransport.CSRPortPCForecastTransport.decoder_input_pc v) (B k src E) !fit_idempotent.
 - rewrite E in Fire. rewrite andbF in Fire. exact Fire.
Qed.
End Edge.
Print Assumptions step.
End CSRPortPCIntakeStep.
