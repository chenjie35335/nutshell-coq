From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerRowsExact
 CheckerSnapshot RFPortObservation TLBAddressRunScope TLBAddressQueueMemory TLBPairedQueue TLBWalkLink
 TLBReadMuxGeneral TLBAddressPath.
From NutFixed Require Import MemoryPayloadReceipt MemoryPayloadLevel TLBAddressCursor RFPortStorage.
From NutFixed Require Import RFPortJointWalkActive RFPortJointWalkRegister RFPortJointWalkWait
 RFPortJointWalkSelect RFPortJointBus RFPortProduct MemoryPayloadCountdown MemoryPayloadPortTag
 MemoryPayloadRetention MemoryPayloadAccepted.
From NutFixed Require Import MemoryPayloadTagHistory.
From NutFixed Require Import MemoryPayloadDescend MemoryPayloadOccupancy TLBAddressBuilders.
From NutFixed Require Import MemoryPayloadOlder MemoryPayloadDepth.
Module MemoryPayloadRestart.
Import TLBAddressQueueMemory.TLBAddressQueueMemory ActualFlatEdgeView ActualRegisterLane
 CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples MemoryPayloadReceipt.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Local Notation starts:=TLBAddressPath.start.
Local Notation advances:=TLBAddressPath.advance.
Local Notation accepted:=TLBPairedQueue.accepted.
Local Notation port:=MemoryPayloadLevel.port.
Local Notation bit:=TLBAddressPath.bit.
Local Notation pending:=MemoryPayloadTagHistory.pending.
Definition restarted d past:Prop:=
 exists z tail,TLBWalkLink.written (port d) past=Some(z,tail) /\
 has starts (offset (accepted (port d)) past)=true.
Section History.
Variables (choices:F.invalid_choices) (init:C.sample) (initial:C.circuit_state).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial.
Lemma follow xs prev past:RFObservation.logged choices initial xs prev past ->
 forall ph i mid (v:edge_view choices ph prev i mid)
   ph' j final (w:edge_view choices ph' mid j final),
 pending (lane_store w) ->
 RFJointWalkActive.in_walk (C.fit (Fuint 3) (Store.acc 4297%num (lane_store v))) /\
 (starts (lane_store v)=false ->pending (lane_store v)).
Proof.
 move=> Log ph i mid v ph' j final w Busy.
 have Snap:=RFStorage.snapshot v. unfold MemoryPayloadTagHistory.pending in Busy.
 rewrite (RFJointWalkRegister.current_carry w _ (view_root v))
     (RFJointWalkRegister.next_value v (RFJointWalkSelect.t4297 Snap)) in Busy.
 case On:(is_zero (Store.acc 3623%num (lane_store v))) in Busy;last by case:Busy;discriminate.
 split;first exact Busy.
 have Trace:=RFJointBus.execution _ _ _ _ _ Log.
 have Width:=RFJointWalkWait.width choices _ initial xs _ _ _ _ v Init Trace.
 have [First|[Running _]]:=RFJointWalkActive.previous Snap Width Busy.
 - by rewrite (MemoryPayloadCountdown.first Snap First Busy).
 exact (fun _=>Running).
Qed.
Lemma repeat_source z tail l:accepted l z ->advances z=false ->
 forall gap xs prev,RFObservation.logged choices initial xs prev (gap++z::tail) ->
 forall ph i st (w:edge_view choices ph prev i st),pending (lane_store w) ->
 has starts gap=true.
Proof.
 move=> Taken Stop. elim=>[|y suffix IH];move=> xs prev Log ph i st w Busy;cbn [cat] in Log.
 - have [q [a [j [v [Old [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
   subst z. have [Run _]:=follow _ _ _ Old _ _ _ v _ _ _ w Busy.
   have Snap:=RFStorage.snapshot v.
   have Select:=MemoryPayloadAccepted.from_queue Snap l Taken.
   have Count:MemoryPayloadDepth.count (lane_store v).
   { unfold MemoryPayloadDepth.count,TLBAddressPath.bit,lane_store.
     rewrite !negbK (MemoryPayloadPortTag.twin Snap). exact Select. }
   have Trace:=RFJointBus.execution _ _ _ _ _ Old.
   have Width:=RFJointWalkWait.width choices _ initial q _ _ _ _ v Init Trace.
   have /andP[/andP[_ Wait] _]:=Select.
   have [r [_ Word]]:=MemoryPayloadTagHistory.active choices _ initial Init
     _ _ _ Old _ _ _ v (or_intror (RFJointWalkSelect.detects5059 Snap Width (negbTE Wait))).
   have [b [c [Bits Pos]]]:=MemoryPayloadTagHistory.tag_bits r. rewrite Bits in Word.
   have Adv:=MemoryPayloadDepth.step Snap b c Word Pos Count Run.
   by rewrite Stop in Adv.
 have [q [a [j [v [Old [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 subst y. cbn [has]. case First:(starts (lane_store v));first reflexivity.
 exact (IH _ _ Old _ _ _ v (proj2 (follow _ _ _ Old _ _ _ v _ _ _ w Busy) First)).
Qed.
Theorem prior xs prev span r past d:
 RFObservation.logged choices initial xs prev (span++r::past) ->
 advances r ->bit r 5171%num=d ->bit r (TLBPairedQueue.full (port d)) ->
 restarted d past.
Proof.
 move=> Log Adv Mark Full.
 have [z [tail [W Why]]]:=MemoryPayloadOlder.prior choices _ initial Init xs prev span r past d Log Adv Mark Full.
 exists z,tail. split;first exact W. case:Why=>[Stop|Yes];last exact Yes.
 rewrite as_scan in W. have [Split Taken]:=cut _ _ _ _ W.
 revert xs prev Log. induction span as [|y gap IH];move=> xs prev Log;cbn [cat] in Log.
 2:{ have [q [a [i [v [Old _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log. exact (IH q a Old). }
 have [q [a [i [v [Old [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log. subst r.
 have Trace:=RFJointBus.execution _ _ _ _ _ Old.
 have Width:=RFJointWalkWait.width choices _ initial q _ _ _ _ v Init Trace.
 have /andP [/andP [/andP [/andP [/andP [_ Wait] _] _] _] _]:=Adv.
 rewrite {1}Split in Old.
 exact (repeat_source z tail (port d) Taken Stop _ _ _ Old _ _ _ v
   (or_intror (RFJointWalkSelect.detects5059 (RFStorage.snapshot v) Width (negbTE Wait)))).
Qed.
End History.
Print Assumptions prior.
End MemoryPayloadRestart.
