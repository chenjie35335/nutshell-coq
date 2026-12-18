From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution ResetExecution CheckerRows CheckerSnapshot CheckerWiring CSRTypePath PCPortRegisters CSRPortDecode.
From NutFixed Require Import PCPortQueue.
From NutFixed Require Import CSRPortEventQueueBanks CSRPortEventQueueRead CSRPortEventQueuePushTypes.
From NutFixed Require Import CSRPortEventQueuePush.
From NutFixed Require Import CSRPortEventQueueStep CSRPortQueueCursor.
From NutFixed Require Import RFPortObservation RFPortCSRHistory CSRPortHistoryExtras ActualEdgeSnapshot.
From NutFixed Require CSRPortEventOrigin CSRPortEventCapture CSRPortEventBanks.
From NutFixed Require Import CSRPortData CSRPortEventPacket CSRPortEventPacked CSRPortEventTrace
 CSRPortIllegal CSRPortLocal CSRPortALU CSRPortIdleControl CSRPortIdleWiring CSRPortSystemActive
 EventPortVector EventPortSources CSRPortTrapPulse CSRPortModeTime RFPortRun.
From NutFixed Require Import CSRPortAsyncBits CSRPortEventRequests MemoryExceptionRunScope RFPortJointWindow.
From NutFixed Require Import RFPortJointEventVisible EventPortCommit MemoryEventActual.
From NutFixed Require Import MemoryPayloadCausesISA EventReplayCauseInput.
From NutFixed Require Import EventReplayIssue.
From NutFixed Require Import EventReplayDemand.
From NutFixed Require Import RFPortStorage CSRPortCandidate CSRPortUnitRetire CSRPortIdleTypes
 CSRPortTrapLogic EventInterruptCone.
From NutFixed Require Import CSRPortIRQPolicy CSRPortIRQMachineHistory CSRPortEventIRQSlices EventReplayPriorBoundary EventReplayIRQCapture.
Module EventReplayIRQFilters.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData
 CSRPortEventTrace.CSRPortEventTrace CSRPortEventPacked.CSRPortEventPacked
 CSRPortEventQueueRead.CSRPortEventQueueRead CSRPortEventIRQSlices.CSRPortEventIRQSlices.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Local Notation irq:=CSRPortTrapPulse.CSRPortTrapPulse.irq.
Local Notation safe:=EventInterruptCone.EventInterruptCone.safe_capture.
Local Notation masked:=MemoryPayloadCausesISA.blocked.
Local Notation lo:=NBitsDef.low.
Definition reduced (d:option (Store.t*bool)):=match d with
 | Some (p,_)=>forall i,i \in [::0;2;4;6;8;10] ->
    nth false (lo 12 (Store.acc 76585%num p)) i=true ->
    nth false (lo 12 (Store.acc 76587%num p)) i=true ->
    nth false (lo 12 (MemoryPayloadCausesISA.mask p)) i=false
 | None=>True end.
Definition compared (d:option (Store.t*bool)) (reference:bits):=match d with
 | Some (p,_)=>forall i,i \in [::0;2;4;6;8;10] ->
    nth false (lo 12 (Store.acc 76587%num p)) i=true ->
    nth false (lo 12 (MemoryPayloadCausesISA.mask p)) i=true ->
    nth false (lo 12 (Store.acc 76585%num p)) i=nth false reference i
 | None=>True end.
Lemma compare d reference:CSRPortIRQPolicy.CSRPortIRQPolicy.machine reference ->
 (reduced d <->compared d reference).
Proof.
 move=> [a [b [c [u [e [f Eq]]]]]].
 have Off:forall i,i \in [::0;2;4;6;8;10] ->nth false reference i=false.
 { move=> i K. rewrite Eq. move:K. rewrite !in_cons in_nil.
   by move=> /orP[/eqP->|/orP[/eqP->|/orP[/eqP->|/orP[/eqP->|/orP[/eqP->|/orP[/eqP->|]]]]]]. }
 case:d=>[[p v]|]; last exact (iff_refl _).
 split.
 - move=> H i K P M. rewrite (Off i K).
   case A:(nth false (lo 12 (Store.acc 76585%num p)) i);last reflexivity.
   have X:=H i K A P. by rewrite M in X.
 move=> H i K A P.
 case M:(nth false (lo 12 (MemoryPayloadCausesISA.mask p)) i);last reflexivity.
 have X:=H i K P M. by rewrite (Off i K) A in X.
Qed.
Lemma subset d:masked d->reduced d.
Proof.
 case:d=>[[p b]|]; last exact (fun _=>I).
 move=> H i K. refine (H i _). move:K. rewrite !in_cons in_nil.
 by move=> /orP[/eqP->|/orP[/eqP->|/orP[/eqP->|/orP[/eqP->|/orP[/eqP->|/orP[/eqP->|]]]]]].
Qed.
Lemma nth3 n (a b c:bits):size a=n->size b=n->size c=n->
 forall i,i<n ->nth false (andB (andB a b) c) i=(nth false a i && nth false b i && nth false c i).
Proof.
 elim:n a b c=>[|n IH] a b c;first by move=> _ _ _ [|i].
 case:a=>[|u a];first discriminate. case:b=>[|v b];first discriminate. case:c=>[|w c];first discriminate.
 move=> A B C0. rewrite !andB_cons. move=>[|i] Bound;first reflexivity.
 exact (IH _ _ _ (Nat.succ_inj _ _ A) (Nat.succ_inj _ _ B) (Nat.succ_inj _ _ C0) i Bound).
Qed.
Section History.
Context {choices init start xs states past}
 (Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start)
 (Log:RFObservation.logged choices start xs states past).
Context {phase sample final} (v:edge_view choices phase states sample final).
Local Notation x:=(lane_store v).
Local Notation d:=(origin past).
Lemma lifted:reduced d->EventReplayIRQCapture.even_off x.
Proof.
   have E1:active x 76001%num=CSRPortEventPacket.CSRPortEventPacket.value Flag1 d:=CSRPortEventPacket.CSRPortEventPacket.actual _ _ _ _ _ _ Init Log _ _ _ v CSRPortEventBanks.CSRPortEventBanks.F76001.
   have E3:active x 76003%num=CSRPortEventPacket.CSRPortEventPacket.value Flag3 d:=CSRPortEventPacket.CSRPortEventPacket.actual _ _ _ _ _ _ Init Log _ _ _ v CSRPortEventBanks.CSRPortEventBanks.F76003.
   have E5:active x 76005%num=CSRPortEventPacket.CSRPortEventPacket.value Flag5 d:=CSRPortEventPacket.CSRPortEventPacket.actual _ _ _ _ _ _ Init Log _ _ _ v CSRPortEventBanks.CSRPortEventBanks.F76005.
   have E7:active x 76007%num=CSRPortEventPacket.CSRPortEventPacket.value Flag7 d:=CSRPortEventPacket.CSRPortEventPacket.actual _ _ _ _ _ _ Init Log _ _ _ v CSRPortEventBanks.CSRPortEventBanks.F76007.
   have E9:active x 76009%num=CSRPortEventPacket.CSRPortEventPacket.value Flag9 d:=CSRPortEventPacket.CSRPortEventPacket.actual _ _ _ _ _ _ Init Log _ _ _ v CSRPortEventBanks.CSRPortEventBanks.F76009.
   have E11:active x 76011%num=CSRPortEventPacket.CSRPortEventPacket.value Flag11 d:=CSRPortEventPacket.CSRPortEventPacket.actual _ _ _ _ _ _ Init Log _ _ _ v CSRPortEventBanks.CSRPortEventBanks.F76011.
 rewrite /EventReplayIRQCapture.even_off E11 E9 E7 E5 E3 E1.
 case Src:(origin past)=>[[pkt side]|];last by move=> _;repeat split.
 move=> Clear.
 have [ph [st [te [ss [Snap Eq]]]]]:=CSRPortEventPacket.CSRPortEventPacket.logged _ _ _ _ _ _ _ Log Src.
 subst pkt.
 have Len:size (Store.acc 76694%num (C.current_values st))= 12.
 { by rewrite (EventValidIRQSource.actual Snap) /EventValidIRQSource.sources !size_andB !size_low. }
 have V:EventValidIRQVisible.vector (Some (C.current_values st,side))=Store.acc 76694%num (C.current_values st).
 { rewrite -(EventValidIRQVisible.rebuild _ Len) /EventValidIRQVisible.vector.
   by rewrite !(EventValidIRQVisible.one Snap side). }
 have Off:forall i,i<12 -> i \in [::0;2;4;6;8;10] ->
   nth false (EventValidIRQVisible.vector (Some (C.current_values st,side))) i=false.
 { move=> i Bound K. rewrite V (EventValidIRQSource.actual Snap) /EventValidIRQSource.sources
     (MemoryPayloadCausesISA.actual_mask Snap) (nth3 12 _ _ _ (size_low _ _) (size_low _ _) (size_low _ _) i Bound).
   exact (proj2 (EventValidIRQSource.triple _ _ _) (Clear i K)). }
 refine (conj (Off 0 Logic.eq_refl Logic.eq_refl) (conj (Off 2 Logic.eq_refl Logic.eq_refl)
    (conj (Off 4 Logic.eq_refl Logic.eq_refl) (conj (Off 6 Logic.eq_refl Logic.eq_refl)
    (conj (Off 8 Logic.eq_refl Logic.eq_refl) (Off 10 Logic.eq_refl Logic.eq_refl)))))).
Qed.
Theorem capture:active x 75994%num=true -> (masked d <->safe x=true /\ reduced d).
Proof.
 move=> Accepted.
 have Unit:irq x=true -> Store.acc 8367%num x=from_nat 3 3.
 { move=> Yes. case:(EventReplayPriorEventOverride.classify _ _ _ _ _ _ Init Log _ _ _ v)=>[[U _]|[No _]];first exact U.
   have Q:=proj1 (EventReplayDemand.silence _ _ _ _ _ Log) No.
   have E:=proj2 (iff_trans (@EventValidIRQVisible.irq_iff _ _ _ _ _ _ Init Log _ _ _ v)
      (MemoryPayloadCausesISA.emitted _ _ _ _ _ Log)) Q.
   by rewrite Yes in E. }
 have Rule:=EventReplayIRQCapture.exact_irq (RFStorage.snapshot v) Accepted Unit.
 have Source:=iff_trans (@EventValidIRQVisible.irq_iff _ _ _ _ _ _ Init Log _ _ _ v)
      (MemoryPayloadCausesISA.emitted _ _ _ _ _ Log).
 split.
 - move=> M. exact (conj (proj1 (proj1 Rule (proj2 Source M))) (subset _ M)).
 move=> [S0 R0]. exact (proj1 Source (proj2 Rule (conj S0 (lifted R0)))).
Qed.
Theorem actual {p1 p2 j k s1 s2}
 (w:edge_view choices p1 final j s1) (u:edge_view choices p2 s1 k s2):
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] states sample false=Some final ->
 R.eval_module choices p1 1 [::lo_module_0] 0%num [::] final j false=Some s1 ->
 R.eval_module choices p2 1 [::lo_module_0] 0%num [::] s1 k false=Some s2 ->
 active x 75994%num=true ->
 (masked d <->safe x=true /\ compared d (Store.acc 21058%num (lane_store u))).
Proof.
 move=> EX Mid WB On.
 have [MIE _]:=CSRPortIRQMachineHistory.CSRPortIRQMachineHistory.actual v w u init start xs Init
   (CSRPortEventTrace.CSRPortEventTrace.execution _ _ _ _ _ Log) EX Mid WB.
 have Quiet:=capture On. have Both:=compare d _ MIE.
 split.
 - move=> M. have [A B]:=proj1 Quiet M. exact (conj A (proj1 Both B)).
 move=> [A B]. exact (proj2 Quiet (conj A (proj2 Both B))).
Qed.
End History.
Print Assumptions actual.
End EventReplayIRQFilters.
