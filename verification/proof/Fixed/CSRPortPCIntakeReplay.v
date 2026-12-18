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
From NutFixed Require Import TLBExecution RFPortObservation CSRPortPCProtocol CSRPortPCClock CSRPortPCReplay
 CSRPortPCIntake CSRPortPCIntakeSpan CSRPortPCIntakeStep CSRPortPCFIFO.
Module CSRPortPCIntakeReplay.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCIntakeSpan.CSRPortPCIntakeSpan
 CSRPortPCProtocol.CSRPortPCProtocol.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp R.eval_module.
Definition stream choices inputs :=
 forall start xs final x past rest,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (x::past) ->
 active x past.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Source:stream choices inputs.
Theorem commands start past:
 ProtocolRun.initial_run choices inputs start ->
 forall xs final rest,samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final past -> tied past.
Proof.
 move=> Init. induction past as [|x past IH];move=> xs final rest Split Log;first reflexivity.
 have [p [prev [i [w [Tail [V [P Eval]]]]]]]:=peel _ _ _ _ _ _ Log.
 have Cut:samples inputs=cat p (i::rest) by rewrite Split P -cats1 -catA.
 subst x.
 have Reset:=CSRPortPCClock.CSRPortPCClock.reset w _ _ _ _ Run Cut Eval.
 have Bit:Store.acc 2%num (lane_store w)=[::cold (lane_store w)]
   by rewrite /cold Reset;case:(size p==0).
 have [Out Step]:=CSRPortPCIntakeStep.CSRPortPCIntakeStep.step w _ _ _ _ Init Tail Bit.
 exact (hold _ _ (IH _ _ _ Cut Tail) Out Step (Source _ _ _ _ _ _ Init Split Log)).
Qed.
Theorem derive:CSRPortPCReplay.CSRPortPCReplay.line choices inputs.
Proof.
 move=> start xs final x past rest Init Split Log _ _ Push.
 have [p [prev [i [w [Tail [V [P Eval]]]]]]]:=peel _ _ _ _ _ _ Log.
 have Cut:samples inputs=cat p (i::rest) by rewrite Split P -cats1 -catA.
 subst x.
 have Reset:=CSRPortPCClock.CSRPortPCClock.reset w _ _ _ _ Run Cut Eval.
 have Bit:Store.acc 2%num (lane_store w)=[::cold (lane_store w)]
   by rewrite /cold Reset;case:(size p==0).
 have [Out _]:=CSRPortPCIntakeStep.CSRPortPCIntakeStep.step w _ _ _ _ Init Tail Bit.
 exact (before _ _ (commands _ _ Init _ _ _ Cut Tail) Out Push).
Qed.
End Run.
Print Assumptions derive.
End CSRPortPCIntakeReplay.
