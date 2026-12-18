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
Module MemoryPayloadDescend.
Import TLBAddressQueueMemory.TLBAddressQueueMemory ActualFlatEdgeView ActualRegisterLane
 CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples MemoryPayloadReceipt.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Local Notation launch:=TLBWalkLink.launch.
Local Notation tag:=MemoryPayloadCountdown.tag.
Local Notation page:=MemoryPayloadPortTag.page.
Local Notation starts:=TLBAddressPath.start.
Local Notation advances:=TLBAddressPath.advance.
Local Notation accepted:=TLBPairedQueue.accepted.
Definition below p (t:bits):Prop:=match p with
 |Level0=>t<>[::true;true]
 |Level1=>t=[::true;false]
 |Level2=>False
 end.
Lemma distinct p t:below p t -> t=page p ->False.
Proof. destruct p;cbn [below MemoryPayloadPortTag.page].
- move=> F. exact (False_rect _ F).
- by move=> ->.
- exact (fun h e=>h e).
Qed.
Lemma classified l p r:parent l=Some p ->MemoryPayloadRetention.valid r ->
 update r ->starts r=false ->accepted p r ->below p (tag r).
Proof.
 move=> Par Valid Up NotRoot Taken.
 have Adv:=MemoryPayloadRetention.advance _ Up (negbT NotRoot).
 unfold MemoryPayloadCountdown.tag. rewrite NotRoot.
 destruct l;cbn [parent] in Par;last discriminate.
 - injection Par as E. subst p.
   rewrite (Valid Adv false Taken). reflexivity.
 injection Par as E. subst p. rewrite (Valid Adv true Taken).
 cbn [below]. discriminate.
Qed.
Lemma step p r y:below p (tag r) ->starts y=false ->
 (exists b,tag r=[::b;true]) ->below p (tag y).
Proof.
 move=> Old No [b E]. rewrite E in Old.
 unfold MemoryPayloadCountdown.tag. rewrite No.
 destruct p;cbn [below] in Old |- *;try contradiction;try discriminate Old.
 by case:(TLBAddressPath.bit y 5171%num);discriminate.
Qed.
Section History.
Variables (choices:F.invalid_choices) (init:C.sample) (initial:C.circuit_state).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial.
Lemma strip p past r span:launch past=Some r ->below p (tag r) ->
 has starts span=false ->
 forall xs prev,RFObservation.logged choices initial xs prev (span++past) ->
 has (accepted p) span=false /\
 exists r',launch (span++past)=Some r' /\ below p (tag r').
Proof.
 move=> Start Lower. induction span as [|y tail IH];move=> No xs prev Log.
 - split;first reflexivity. exists r. exact (conj Start Lower).
 cbn [has] in No. case First:(starts y) in No;first discriminate.
 cbn [cat] in Log.
 have [q [a [i [v [Old [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [Quiet [t [Latest Sub]]]:=IH No _ _ Old.
 have Clean:accepted p y=false.
 { case Hit:(accepted p y);last reflexivity.
   have [found [K Word]]:=MemoryPayloadTagHistory.accepted choices _ initial Init
      xs prev [::] y (tail++past) p Log Hit.
   rewrite Latest in K. injection K as E. subst found.
   exact (False_rect _ (distinct p _ Sub Word)). }
 split;first by cbn [has];rewrite Clean Quiet.
 cbn [cat TLBWalkLink.launch]. rewrite First.
 case Adv:(advances y).
 - exists y. split;first reflexivity. apply (step p t y Sub First).
   subst y. have Snap:=RFStorage.snapshot v.
   have Trace:=RFJointBus.execution _ _ _ _ _ Old.
   have Width:=RFJointWalkWait.width choices _ initial q _ _ _ _ v Init Trace.
   have /andP [/andP [/andP [/andP [/andP [_ Wait] _] _] _] _]:=Adv.
   have [found [K Word]]:=MemoryPayloadTagHistory.active choices _ initial Init
      _ _ _ Old _ _ _ v (or_intror (RFJointWalkSelect.detects5059 Snap Width (negbTE Wait))).
   rewrite Latest in K. injection K as E. subst found.
   have [b [c [Bits _]]]:=MemoryPayloadTagHistory.tag_bits t.
   rewrite Bits in Word.
   have High:=MemoryPayloadCountdown.upper Snap b c Word Adv.
   exists b. by rewrite Bits High.
 exists t. exact (conj Latest Sub).
Qed.
Theorem stable xs prev ref span past l y earlier r tail p:
 RFObservation.logged choices initial xs prev (ref::span++past) ->
 TLBWalkLink.witness l ref span=Some(y,earlier) ->
 scan update earlier=Some(r,tail) ->
 parent l=Some p -> starts r=false -> accepted p r ->
 has starts (gap l ref span y++offset update earlier)=false ->
 has (accepted p) (gap l ref span y++offset update earlier)=false.
Proof.
 move=> Log W Scan Child NotRoot Taken Quiet.
 have [Cut _]:=witnessed _ _ _ _ _ W.
 have [Eq Act]:=MemoryPayloadReceipt.cut _ _ _ _ Scan.
 have Launch:launch (r::tail++past)=Some r.
 { cbn [TLBWalkLink.launch]. unfold update in Act. by rewrite Act. }
 have [q [a [i [v [Old _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have Split:span++past=(gap l ref span y++offset update earlier)++(r::tail++past).
 { rewrite {1}Cut -catA -catA. apply (f_equal (cat (gap l ref span y))).
   by rewrite {1}Eq -catA. }
 rewrite Split in Old.
 have [_ Valid]:=MemoryPayloadRetention.history choices _ initial _ _ _ Init Old.
 have Sub:below p (tag r).
 { refine (classified l p r Child _ Act NotRoot Taken).
   apply Valid. apply MemoryPayloadRetention.in_tail. by left. }
 exact (proj1 (strip p _ r _ Launch Sub Quiet q a Old)).
Qed.
End History.
Print Assumptions stable.
End MemoryPayloadDescend.
