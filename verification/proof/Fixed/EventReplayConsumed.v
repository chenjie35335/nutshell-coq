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
From NutFixed Require Import EventReplayWindow EventReplayPacket EventReplayCommit EventReplayInstruction
 EventReplayPayload EventReplayCause EventReplayIssue EventReplayValid EventReplayCauseInput MemoryPayloadCausesISA CommitPCContract.
From NutFixed Require Import EventReplayDetail MemoryPayloadResolved CSRPortPCPulse MemoryPayloadBlend MemoryPayloadRetire
 MemoryDataAddressReference EventReplayIFetch EventReplayIChoice CSRPortThreeView.
From NutFixed Require Import EventReplayDemand EventReplayArchitectural.
Module EventReplayConsumed.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane EventReplayWindow
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 EventPortVector.EventPortVector CSRPortModeTime.CSRPortModeTime CSRPortData.CSRPortData.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Local Notation physical:=EventPortSources.EventPortSources.physical.
Local Notation fires:=CSRPortPCPulse.CSRPortPCPulse.fires.
Local Notation origin:=CSRPortEventTrace.CSRPortEventTrace.origin.
Local Notation signals:=CSRPortEventRequests.CSRPortEventRequests.signals.
Local Notation blocked:=MemoryPayloadCausesISA.blocked.
Local Notation sync:=EventReplayIssue.synchronous.
Local Notation accepted:=EventReplayIssue.accepted.
Local Notation compact:=EventReplayDemand.compact.
Local Notation selected:=EventReplayDemand.selected.
Definition reference choices tick y w x past:=
 let missing:=EventReplayIFetch.denied choices tick y in
 let inst:=if missing then from_nat 32 19 else
  CSRPortThreeView.CSRPortThreeView.payload (fit (EventReplayPacket.inst x past)) in
 EventReplayDetail.exceptions y w inst (MemoryPayloadResolved.height y (w::x::past))
 (MemoryPayloadResolved.entry y (w::x::past)) missing.
Lemma final_reference choices inputs y w x past:
 reference choices (R.observation_phase inputs) y w x past=
 EventReplayArchitectural.exceptions choices inputs y w x past.
Proof. reflexivity. Qed.
Definition outcome m:=if raised m then Some (cause m) else None.
Definition safe choices tick y w x past:=
 accepted x=true -> blocked (origin past) /\
 outcome (sync x past)=(if fires w then outcome (reference choices tick y w x past) else None).
Definition conditions choices start path (_ _:C.circuit_state) final x y :=
 forall w past, RFObservation.logged choices start path final (y::w::x::past) ->
 safe choices (F.Cycle (size path).-1) y w x past.
Lemma empty_cause m:raised m=false ->cause m=0.
Proof.
 move=> Empty.
 have Off:forall b,List.In b (vector m) -> b=false.
 { move=> [|] I;last reflexivity.
   have H:=CSRPortEventRequests.CSRPortEventRequests.member_raises _ I.
   rewrite /raised H in Empty. discriminate. }
 rewrite /cause.
 rewrite (Off (b3 m) ltac:(do 3 right;by left)).
 rewrite (Off (b12 m) ltac:(do 12 right;by left)).
 rewrite (Off (b1 m) ltac:(do 1 right;by left)).
 rewrite (Off (b2 m) ltac:(do 2 right;by left)).
 rewrite (Off (b0 m) ltac:(by left)).
 rewrite (Off (b11 m) ltac:(do 11 right;by left)).
 rewrite (Off (b9 m) ltac:(do 9 right;by left)).
 rewrite (Off (b8 m) ltac:(do 8 right;by left)).
 rewrite (Off (b6 m) ltac:(do 6 right;by left)).
 rewrite (Off (b4 m) ltac:(do 4 right;by left)).
 rewrite (Off (b15 m) ltac:(do 15 right;by left)).
 rewrite (Off (b13 m) ltac:(do 13 right;by left)).
 rewrite (Off (b7 m) ltac:(do 7 right;by left)).
 rewrite (Off (b5 m) ltac:(do 5 right;by left)).
 reflexivity.
Qed.
Lemma equal a b:outcome a=outcome b <-> selected a b.
Proof.
 rewrite /outcome /selected. split.
 - case A:(raised a);case B:(raised b);try discriminate.
   + move=> E. exact (conj Logic.eq_refl (Some_inj E)).
   move=> _. split;first reflexivity. by rewrite (empty_cause _ A) (empty_cause _ B).
 by move=> [-> ->].
Qed.
Lemma absent a:outcome a=None <->raised a=false.
Proof. rewrite /outcome. case:(raised a);split;by move=> H. Qed.
Lemma exact_choice (issued live:bool) (quiet:Prop) (a b:mask):
 (live=true -> issued=true) ->
 ((issued=true -> quiet /\ outcome a=(if live then outcome b else None)) <->
 ((live=true ->selected a b) /\ (issued=true -> quiet /\ (live=false ->raised a=false)))).
Proof.
 move=> Transfer. split.
 - move=> Rule. split.
   + move=> On. have E:=proj2 (Rule (Transfer On)). rewrite On in E. exact (proj1 (equal a b) E).
   move=> Good. have [Q E]:=Rule Good. split;first exact Q.
   move=> Off. rewrite Off in E. exact (proj1 (absent a) E).
 move=> [Raised Async] Good. have [Q Off]:=Async Good. split;first exact Q.
 case H:live;[exact (proj2 (equal a b) (Raised H))|exact (proj2 (absent a) (Off H))].
Qed.
Lemma issue {choices phase states state te} (snap:S.snapshot choices phase states state te):
 let x:=C.current_values state in active x 75994%num=accepted x.
Proof.
 move=> x. rewrite /active /x (path_value snap _ _ _ _ EventPortCommit.EventPortCommit.accepted) -(EventReplayIssue.issued snap).
 by case:(Store.acc _ _)=>[|[] [|a tl]].
Qed.
Theorem at_prefix choices init initial xs final y w x past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial ->
 RFObservation.logged choices initial xs final (y::w::x::past) ->
 (safe choices (F.Cycle (size xs).-1) y w x past <->compact x y past).
Proof.
 move=> Init Log.
 have [p2 [s1 [k [uv [Tail [U [Full WB]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [p1 [s0 [j [wv [LogX [W [S1 Mid]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 have [pre [prev [i [v [Old [X [S0 EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ LogX.
 subst y w x.
 pose y:=lane_store uv. pose z:=lane_store wv. pose x:=lane_store v.
 have Snap:=PCPortRegisters.PCPortRegisters.snap uv.
 have SnapX:=PCPortRegisters.PCPortRegisters.snap v.
 have [I _]:=EventReplayPacket.actual _ _ _ _ _ _ _ _ v Old.
 have Pulse:active y 11610%num=fires z:=proj1 (CSRPortPCPulse.CSRPortPCPulse.pulse wv uv).
 have Accept:active x 75994%num=accepted x:=issue SnapX.
 have Transfer:fires z=true -> accepted x=true.
 { move=> Fire. have Live:=Logic.eq_trans Pulse Fire.
   have [_ Enable]:=EventPortCommit.EventPortCommit.commit_capture v wv uv (negbTE Live).
   rewrite -Accept /active /x Enable. reflexivity. }
 have Fetch:is_zero (Store.acc 75730%num y)=EventReplayIFetch.denied choices (F.Cycle (size p2)) y:=
  EventReplayIFetch.actual Snap (EventReplayIChoice.evaluated _ _ _ _ _ _ WB).
 have Source:fires z=true -> physical y=reference choices (F.Cycle (size p2)) y z x past.
 { move=> Fire. have Live:is_zero (Store.acc 11610%num y)=false:=negbTE (Logic.eq_trans Pulse Fire).
   have Word:=MemoryPayloadRetire.actual v wv uv Live.
   rewrite /MemoryPayloadRetire.instruction I in Word.
   have Heights:forall r,List.In r (MemoryDataAddressReference.MemoryDataAddressReference.st++
      MemoryDataAddressReference.MemoryDataAddressReference.ld) ->
     Store.acc (MemoryPayloadBlend.off r 55%num) y=MemoryPayloadResolved.height y (z::x::past).
   { move=> r M. exact (proj1 (MemoryPayloadResolved.actual Snap _ initial xs (z::x::past) Init Log r M)). }
   have Entries:forall r,List.In r (MemoryDataAddressReference.MemoryDataAddressReference.st++
      MemoryDataAddressReference.MemoryDataAddressReference.ld) ->
     Store.acc (MemoryPayloadBlend.off r 55%num) y<>from_nat 2 3 ->
     Store.acc (MemoryPayloadBlend.off r 157%num) y=MemoryPayloadResolved.entry y (z::x::past).
   { move=> r M. exact (proj2 (MemoryPayloadResolved.actual Snap _ initial xs (z::x::past) Init Log r M)). }
   have D:=EventReplayDetail.actual wv uv Live _ _ Heights Entries.
   rewrite Word in D. rewrite /reference -Fetch. exact D. }
 have Issue:signals x (origin past)=sync x past:=EventReplayIssue.actual SnapX past.
 change (safe choices (F.Cycle (size xs).-1) y z x past <->compact x y past).
 rewrite Full size_rcons /safe /compact Pulse Accept Issue.
 have Eq:(if fires z then outcome (reference choices (F.Cycle (size p2)) y z x past) else None)=
      (if fires z then outcome (physical y) else None).
 { case F0:(fires z);last reflexivity. by rewrite (Source F0). }
 rewrite Eq. exact (exact_choice _ _ _ _ _ Transfer).
Qed.
Theorem equivalent choices inputs:
 windows choices inputs (conditions choices) <->
 windows choices inputs (EventReplayDemand.conditions choices).
Proof.
 split.
 - move=> Raw start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Run EX Mid WB.
   have Need:=Raw _ _ _ _ _ _ _ _ _ _ v w u Init Split Run EX Mid WB.
   move=> z past Log. exact (proj1 (at_prefix _ _ _ _ _ _ _ _ _ Init Log) (Need z past Log)).
 - move=> Raw start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Run EX Mid WB.
   have Need:=Raw _ _ _ _ _ _ _ _ _ _ v w u Init Split Run EX Mid WB.
   move=> z past Log. exact (proj2 (at_prefix _ _ _ _ _ _ _ _ _ Init Log) (Need z past Log)).
Qed.
Print Assumptions equivalent.
Print Assumptions final_reference.
End EventReplayConsumed.
