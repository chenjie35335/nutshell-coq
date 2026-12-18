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
From NutFixed Require Import TLBExecution ActualEdgeSnapshot RFPortObservation CSRPortPCProtocol
 CSRPortPCIBFPulse CSRPortPCIBFBridge CSRPortPCIBFGo.
Module CSRPortPCFetchSuffix.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCProtocol.CSRPortPCProtocol CSRPortPCIBFPulse.CSRPortPCIBFPulse CSRPortPCIBFBridge.CSRPortPCIBFBridge.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma run choices start xs final stores :
 RFObservation.logged choices start xs final stores -> ProtocolRun.execute choices start xs final.
Proof.
 move=> Log. induction Log as [|prefix previous prior sample states st Old IH Eval Root];first reflexivity.
 rewrite /ProtocolRun.execute -cats1 R.execute_samples_append add0n. unfold ProtocolRun.execute in IH.
 rewrite IH. exact (f_equal (fun outcome:option C.circuit_state => match outcome with Some s => Some s | None => None end) Eval).
Qed.

Lemma suffix choices inputs start earlier later:
 forall xs final rest,samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (cat later earlier) ->
 exists p previous remains, samples inputs=cat p remains /\ RFObservation.logged choices start p previous earlier.
Proof.
 induction later as [|x later IH];move=> xs final rest Split Log.
 - exists xs,final,rest. exact (conj Split Log).
 have [p [prev [i [v [Tail [_ [Q _]]]]]]]:=peel _ _ _ _ x (cat later earlier) Log.
 have Rem:samples inputs=cat p (i::rest) by rewrite Split Q -cats1 -catA.
 exact (IH _ _ _ Rem Tail).
Qed.
Theorem requested {choices phase previous sample states} (v:edge_view choices phase previous sample states):
 need (lane_store v)=true ->entering (lane_store v)=true.
Proof.
 move/orP=>[Hit|/orP [Jump|Special]].
 - exact (proj1 (CSRPortPCIBFGo.CSRPortPCIBFGo.enabled (ActualEdgeSnapshot.snap v) Hit)).
 - exact (proj2 (andP Jump)).
 - exact (proj2 (andP Special)).
Qed.
Print Assumptions suffix.
Print Assumptions requested.
End CSRPortPCFetchSuffix.
