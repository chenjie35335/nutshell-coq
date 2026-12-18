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
 CSRPortPCIBFCells CSRPortPCIBFFlush CSRPortPCIBFMode CSRPortPCIBFBridge CSRPortPCIBFStep
 CSRPortPCClock CSRPortPCIntake CSRPortPCIntakeReplay CSRPortPCIBFPulse CSRPortPCFIFO
 CSRPortPCResolved77 CSRPortPCReplay CSRPortPCObserved.
From NutFixed Require Import CSRPortPCIBFTrace CSRPortIFUOrdered CSRPortIFUFire CSRPortIFUAlignment
 CSRPortIFUStableHistory CSRPortIFUPop CSRPortPCFetchTrace CSRPortPCFetchFrontier
 CSRPortPCFetchWalk CSRPortPCFetchSuffix CSRPortPCIBFGo.
From NutFixed Require Import CSRPortPCIBFPhase CSRPortPCIntakeSpan.
From NutFixed Require Import CSRPortIFULatest CSRPortPCSelected CSRPortPCSeat CSRPortPCEntry
 CSRPortPCObservedFuture CSRPortPCFuture CSRPortPCResolvedViews CSRPortModeTime.
Module CSRPortIFUSuccessor.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCIBFPulse.CSRPortPCIBFPulse CSRPortPCSelected.CSRPortPCSelected
 CSRPortIFULatest.CSRPortIFULatest.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition gap s:=~~(cold s || clear s) && ~~fire s.
Definition before pre event prior:=exists wait,pre=wait++event::prior /\ all gap wait /\
 cold event=false /\ clear event=false /\ fire event=true.
Definition window choices inputs start y x past src pre event prior:=
 exists xs final rest,
 ProtocolRun.initial_run choices inputs start /\
 samples inputs=cat xs rest /\
 RFObservation.logged choices start xs final (y::x::past) /\
 selected y x past src pre /\ before pre event prior.
Definition applicable choices inputs:=forall start y x past src pre event prior m,
 window choices inputs start y x past src pre event prior ->
 Store.acc 86762%num event=CSRPortPCIBFMode.CSRPortPCIBFMode.code m ->
 CSRPortIFUFire.CSRPortIFUFire.fragments m event.
Lemma previous pre:
 (forall event prior,before pre event prior ->forall m,
 Store.acc 86762%num event=CSRPortPCIBFMode.CSRPortPCIBFMode.code m ->
 CSRPortIFUFire.CSRPortIFUFire.fragments m event) ->latest pre.
Proof.
 induction pre as [|s pre IH];first by [].
 move=> H. cbn [latest]. case C0:(cold s || clear s);first exact I.
 case F0:(fire s).
 - apply (H s pre). exists [::]. have A:cold s=false by move:C0;case:(cold s). have B:clear s=false by move:C0;case:(cold s).
   exact (conj Logic.eq_refl (conj Logic.eq_refl (conj A (conj B F0)))).
 apply IH. move=> event prior [wait [Cut [Quiet Rest]]].
 apply (H event prior). exists (s::wait). split;first by rewrite Cut.
 split;last exact Rest. cbn [all]. by rewrite {1}/gap C0 F0 Quiet.
Qed.
Lemma logged choices inputs start y x past src pre xs final rest:
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::x::past) ->
 selected y x past src pre ->
 exists q st r,samples inputs=cat q r /\ RFObservation.logged choices start q st (src::pre).
Proof.
 move=> Split Log [_ [_ [_ [p [after [before0 [post [_ [Cut [_ [_ [_ [Path _]]]]]]]]]]]]].
 rewrite Cut Path in Log.
 apply (CSRPortPCFetchSuffix.CSRPortPCFetchSuffix.suffix _ _ _ _ (y::x::after++p::post) xs final rest Split).
 by rewrite /= -catA.
Qed.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Traps:CSRPortIFUStableHistory.CSRPortIFUStableHistory.trap_redirect choices inputs.
Hypothesis Rule:applicable choices inputs.
Theorem delivered:usable choices inputs.
Proof.
 move=> start xs final y x past rest src pre Init Split Log Owner.
 have Recent:latest pre.
 { apply previous. move=> event prior Earlier m.
   apply (Rule start y x past src pre event prior m).
   exists xs,final,rest. exact (conj Init (conj Split (conj Log (conj Owner Earlier)))). }
 have [q [st [r [Left At]]]]:=logged _ _ _ _ _ _ _ _ _ _ _ Split Log Owner.
 move:Owner=>[_ [_ [_ [p [after [before0 [post [_ [_ [_ [_ [_ [_ [_ [Good Fired]]]]]]]]]]]]]]].
 rewrite /CSRPortPCSeat.CSRPortPCSeat.fresh negb_or in Good.
 have [Low Clear]:=andP Good.
 exact (CSRPortIFULatest.CSRPortIFULatest.stream _ _ _ Run Traps _ _ _ _ _ _ Init Left At Recent
    (negbTE Low) (negbTE Clear) Fired).
Qed.
Theorem issue:CSRPortPCEntry.CSRPortPCEntry.issued choices inputs.
Proof. exact (CSRPortPCSelected.CSRPortPCSelected.issued _ _ _ Run delivered). Qed.
Theorem source:CSRPortPCObservedFuture.CSRPortPCObservedFuture.execute choices inputs ->
 CSRPortPCFuture.CSRPortPCFuture.source choices inputs.
Proof. exact (CSRPortPCObservedFuture.CSRPortPCObservedFuture.derive _ _ issue). Qed.
End Run.
Print Assumptions source.
End CSRPortIFUSuccessor.
