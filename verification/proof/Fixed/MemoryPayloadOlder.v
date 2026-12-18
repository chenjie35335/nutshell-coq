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
Module MemoryPayloadOlder.
Import TLBAddressQueueMemory.TLBAddressQueueMemory ActualFlatEdgeView ActualRegisterLane
 CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples MemoryPayloadReceipt.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Local Notation launch:=TLBWalkLink.launch.
Local Notation tag:=MemoryPayloadCountdown.tag.
Local Notation page:=MemoryPayloadPortTag.page.
Local Notation starts:=TLBAddressPath.start.
Local Notation advances:=TLBAddressPath.advance.
Local Notation accepted:=TLBPairedQueue.accepted.
Local Notation port:=MemoryPayloadLevel.port.
Local Notation bit:=TLBAddressPath.bit.
Definition stale d past:Prop:=
 exists z tail,TLBWalkLink.written (port d) past=Some(z,tail) /\
 (advances z=false \/ has starts (offset (accepted (port d)) past)=true).
Lemma lower d:MemoryPayloadDescend.below (port d) [::~~d;d].
Proof. destruct d;first discriminate. reflexivity. Qed.
Section History.
Variables (choices:F.invalid_choices) (init:C.sample) (initial:C.circuit_state).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial.
Lemma at_depth xs prev past:RFObservation.logged choices initial xs prev past ->
 forall ph i st (v:edge_view choices ph prev i st),advances (lane_store v) ->
 forall d,bit (lane_store v) 5171%num=d ->
 exists r,launch past=Some r /\ tag r=page (port d).
Proof.
 move=> Log ph i st v Adv D Mark.
 have Snap:=RFStorage.snapshot v.
 have Trace:=RFJointBus.execution _ _ _ _ _ Log.
 have Width:=RFJointWalkWait.width choices _ initial xs _ _ _ _ v Init Trace.
 have /andP [/andP [/andP [/andP [/andP [_ Wait] _] _] _] _]:=Adv.
 have [r [K Word]]:=MemoryPayloadTagHistory.active choices _ initial Init
    _ _ _ Log _ _ _ v (or_intror (RFJointWalkSelect.detects5059 Snap Width (negbTE Wait))).
 exists r. split;first exact K.
 have [b [c [Bits _]]]:=MemoryPayloadTagHistory.tag_bits r.
 rewrite Bits in Word. have High:=MemoryPayloadCountdown.upper Snap b c Word Adv.
 subst c. rewrite Bits. unfold lane_store,TLBAddressPath.bit in Mark.
 rewrite (TLBAddressBuilders.level Snap b Word) in Mark. subst D. by destruct b.
Qed.
Theorem prior xs prev span r past d:
 RFObservation.logged choices initial xs prev (span++r::past) ->
 advances r ->bit r 5171%num=d ->bit r (TLBPairedQueue.full (port d)) ->
 stale d past.
Proof.
 revert xs prev. induction span as [|u t IH];move=> xs prev Log;cbn [cat] in Log.
 2:{ have [p [a [i [v [Old _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log. exact (IH p a Old). }
 move=> Adv Mark Full.
 have [p [a [i [v [Old [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log. subst r.
 have [found [K Word]]:=at_depth _ _ _ Old _ _ _ v Adv _ Mark.
 case W:(TLBWalkLink.written (port d) past)=>[[z tail]|];last first.
 { have [priorState [At Cold]]:=MemoryPayloadOccupancy.unfilled _ _ _ _ _ _ _ Init Old W.
   change (~~is_zero (Store.acc (MemoryPayloadOccupancy.reg (port d)) (lane_store v))=true) in Full.
   by rewrite (MemoryPayloadOccupancy.carry v _ _ At) Cold in Full. }
 exists z,tail. split;first exact W.
 case Earlier:(advances z);last by left.
 right. case Restart:(has starts (offset (accepted (port d)) past));first reflexivity.
 rewrite as_scan in W. have [Split Taken]:=cut _ _ _ _ W.
 have [_ Valid]:=MemoryPayloadRetention.history choices _ initial _ _ _ Init Old.
 have Seen:List.In z past by rewrite {1}Split;apply MemoryPayloadRetention.in_tail;left.
 have Col:=Valid z Seen Earlier d Taken.
 have First:starts z=false.
 { have /andP[/andP[/andP[/andP[/andP[/andP[No _] _] _] _] _] _]:=Earlier.
   unfold TLBAddressPath.start. by rewrite (negbTE No). }
 have Sub:MemoryPayloadDescend.below (port d) (tag z).
 { unfold MemoryPayloadCountdown.tag. rewrite First Col. exact (lower d). }
 have Step:launch (z::tail)=Some z by cbn [TLBWalkLink.launch];rewrite Earlier orbT.
 rewrite {1}Split in Old. rewrite {1}Split in K.
 have [_ [other [Last Bound]]]:=MemoryPayloadDescend.strip choices _ initial Init
    (port d) _ _ _ Step Sub Restart _ _ Old.
 rewrite K in Last. injection Last as Same. subst other.
 exact (False_rect _ (MemoryPayloadDescend.distinct _ _ Bound Word)).
Qed.
End History.
Print Assumptions prior.
End MemoryPayloadOlder.
