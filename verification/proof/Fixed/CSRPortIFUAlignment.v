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
Module CSRPortIFUAlignment.
Import CheckerRows.CheckerRows CSRPortPCResolved.CSRPortPCResolved CSRPortPCIntakeSpan.CSRPortPCIntakeSpan
 CSRPortPCIBFMode.CSRPortPCIBFMode CSRPortPCIBFPorts.CSRPortPCIBFPorts CSRPortPCIBFStep.CSRPortPCIBFStep
 CSRPortPCIBFPhase.CSRPortPCIBFPhase CSRPortPCIBFPulse.CSRPortPCIBFPulse CSRPortPCIBFGo.CSRPortPCIBFGo
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCIntake.CSRPortPCIntake CSRPortIFUOffsets.CSRPortIFUOffsets
 CSRPortIFURequests.CSRPortIFURequests CSRPortPCIBFBridge.CSRPortPCIBFBridge
 ActualFlatEdgeView ActualRegisterLane.
Definition queued:=CSRPortIFURequests.CSRPortIFURequests.address.
Definition deq:=CSRPortPCFetchFrontier.CSRPortPCFetchFrontier.deq.
Definition state m x past:Prop:=
 match m with
 | Idle=>end_pc past=pc (put (queued past))
 | Extra=>end_pc past=pc (put (slice (Store.acc 86760%num x) (queued past)))
 | _=>True
 end.
Definition aligned x past:=forall m,Store.acc 86762%num x=code m ->state m x past.
Definition routing m x:=deq x=(fire x && CSRPortIFUPull.CSRPortIFUPull.gate m x ||
 CSRPortIFUPull.CSRPortIFUPull.cross m x).
Lemma use x past:
 aligned x past -> (need x=true ->queued past=Store.acc 81781%num x) ->fresh x past.
Proof.
 move=> Prior Origin m Mode Here _ _ Need.
 have H:=Prior m Mode. destruct m;try discriminate.
 - rewrite /state (Origin Need) in H. exact H.
 - rewrite /state (Origin Need) in H. by rewrite /record_pc /extra three.
Qed.
Lemma redir: chain S.table S.base regs 39 8561%num 7560%num [::93041;94134].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp.
Lemma restart {choices phase previous sample states} (v:edge_view choices phase previous sample states)
 y past:let x:=lane_store v in
 Store.acc 86762%num y=zeros 2 ->(cold x=true \/ clear x=true) ->aligned y (x::past).
Proof.
 move=> x IdleNow Reset m M. rewrite IdleNow in M. destruct m;try discriminate.
 rewrite /state /queued. cbn [end_pc CSRPortIFURequests.CSRPortIFURequests.address].
 case Cold:(cold x);first reflexivity.
 destruct Reset as [A|A];first by rewrite Cold in A.
 rewrite A /put /CSRPortIFUCursor.CSRPortIFUCursor.fit.
 unfold x,lane_store. by rewrite (path_value (ActualEdgeSnapshot.snap v) _ _ _ _ redir) !fitted_twice.
Qed.
Lemma pop_off m x: routing m x -> fire x=false ->jumping x=false ->special x=false ->deq x=false.
Proof.
 move=> R H J S0. rewrite R H /CSRPortIFUPull.CSRPortIFUPull.cross.
 rewrite /jumping /special in J S0.
 rewrite /CSRPortIFUPull.CSRPortIFUPull.flag.
 move:J S0. by case:(entering x);case:(lsb (Store.acc 86868%num x));case:(lsb (Store.acc 86864%num x));case:(CSRPortIFUPull.CSRPortIFUPull.normal m).
Qed.
Lemma idle_step m x y past:
 cold x=false ->clear x=false ->fire x=false ->
 aligned x past ->Store.acc 86762%num x=code m ->
 transfer m x y ->routing m x ->state (evolve m x) y (x::past).
Proof.
 move=> Warm Clean No Prior Mode [_ [Offset _]] Route.
 have Hold:=Prior m Mode.
 destruct m;try (rewrite /evolve No;exact Logic.I).
 all: rewrite /evolve /ordinary;case J:(jumping x);first exact Logic.I.
 all: case S0:(special x);first exact Logic.I.
 all: rewrite /more /finish No;cbn [andb].
 all: have Pop:=pop_off _ _ Route No J S0.
 all: unfold deq in Pop;have Stop:=No;unfold fire in Stop.
 all: rewrite /state /queued;cbn [end_pc CSRPortIFURequests.CSRPortIFURequests.address];rewrite Warm Clean Stop Pop.
 - exact Hold.
 - rewrite Offset /tag /more No. cbn [andb]. rewrite /slice /fit !fitted_twice. exact Hold.
Qed.
Print Assumptions idle_step.
End CSRPortIFUAlignment.
