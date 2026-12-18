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
From NutFixed Require Import MemoryPayloadLatest MemoryPayloadLocal MemoryPayloadBus
 MemoryPayloadConflict MemoryPayloadReference TLBAddressFields MemoryPayloadOutside.
Module MemoryPayloadHistory.
Import TLBAddressQueueMemory.TLBAddressQueueMemory ActualFlatEdgeView ActualRegisterLane
 CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples MemoryPayloadReceipt.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Local Notation launch:=TLBWalkLink.launch.
Local Notation witness:=TLBWalkLink.witness.
Local Notation tag:=MemoryPayloadCountdown.tag.
Local Notation tier:=MemoryPayloadConflict.tier.
Local Notation depth:=MemoryPayloadReference.n.
Local Notation page:=MemoryPayloadReference.page.
Local Notation vpn:=TLBAddressFields.vpn_index.
Local Notation starts:=TLBAddressPath.start.
Local Notation input:=MemoryPayloadBus.returned.
Lemma scanned xs r:launch xs=Some r ->exists old,scan update xs=Some(r,old).
Proof.
 elim:xs=>[|z zs IH];first discriminate.
 cbn [TLBWalkLink.launch scan]. rewrite /update.
 case:(starts z || TLBAddressPath.advance z);last exact IH.
 move=> [<-]. by exists zs.
Qed.
Lemma index r l:tag r=MemoryPayloadPortTag.page l -> tier r=depth l.
Proof.
 unfold MemoryPayloadCountdown.tag,MemoryPayloadConflict.tier.
 destruct l;case:(starts r);case:(TLBAddressPath.bit r 5171%num);by [].
Qed.
Definition current l ref r old:Prop:=
 let origin:=if starts r then Store.acc 21029%num ref else input old in
 (low 20 (TLBAddressFields.ppn (starts r) origin)=low 20 (page l ref) /\
 high 24 (page l ref)=zeros 24) /\
 (TLBPairedQueue.empty l ref=true ->tier r<>depth l ->
 match MemoryPayloadReference.arm l ref with
 |Some a=>vpn (tier r) (Store.acc a ref)=vpn (depth l) (Store.acc a ref)
 |None=>False end).
Definition local_source l ref span rest:Prop:=
 exists y previous r old,witness l ref span=Some(y,previous) /\
 scan update previous=Some(r,old) /\ current l ref r (old++rest).
Definition past_source l ref dropped:Prop:=
 exists y previous r old,TLBWalkLink.written l dropped=Some(y,previous) /\
 scan update previous=Some(r,old) /\ tag r=MemoryPayloadPortTag.page l /\
 let origin:=if starts r then Store.acc 3603%num r else input old in
 (low 20 (TLBAddressFields.ppn (starts r) origin)=low 20 (page l ref) /\
 high 24 (page l ref)=zeros 24) /\
 match MemoryPayloadReference.arm l ref with
 |Some a=>vpn (depth l) (Store.acc 3621%num r)=vpn (depth l) (Store.acc a ref)
 |None=>False end.
Section Trace.
Variables (choices:F.invalid_choices) (init:C.sample) (initial:C.circuit_state).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial.
Lemma bus xs states prefix previous r old rest:
 RFObservation.logged choices initial xs states (prefix++previous++rest) ->
 scan update previous=Some(r,old) ->Store.acc 3605%num r=input (old++rest).
Proof.
 move=> Log Hit. have [Cut _]:=cut _ _ _ _ Hit. rewrite Cut -catA catA in Log.
 have [p [st Old]]:=MemoryPayloadLatest.after choices initial xs states
   (prefix++offset update previous) (r::old++rest) Log.
 exact (MemoryPayloadBus.consumed choices _ initial Init _ _ _ _ Old).
Qed.
Theorem now xs states ref span rest l:
 RFObservation.logged choices initial xs states (ref::span++rest) ->
 ((exists r,(exists y previous,witness l ref span=Some(y,previous) /\ launch previous=Some r) /\
    MemoryPayloadLocal.residual l ref r) <-> local_source l ref span rest).
Proof.
 move=> Log.
 have Pair:forall y previous r old,witness l ref span=Some(y,previous) ->
    scan update previous=Some(r,old) ->
    (MemoryPayloadLocal.residual l ref r <->current l ref r (old++rest)).
 { move=> y prev r old W Hit. have [Cut _]:=witnessed _ _ _ _ _ W.
   have P:=Log. rewrite Cut -catA in P.
   have Data:=bus _ _ (ref::gap l ref span y) prev r old rest P Hit.
   rewrite /current /MemoryPayloadLocal.residual /MemoryPayloadLocal.origin Data.
   split.
   - move=> [Page Index]. exact (conj Page (fun _=>Index)).
   move=> [Page Index]. split;first exact Page. move=> Different.
   apply Index;last exact Different.
   case Live:(TLBPairedQueue.empty l ref);first reflexivity.
   exact (False_rect _ (Different (index _ _ (MemoryPayloadTagHistory.bound choices _ initial Init
     _ _ ref span rest l y prev r old Log Live W Hit)))). }
 split.
 - move=> [r [[y [prev [W Launch]]] R]].
   have [old Hit]:=scanned _ _ Launch. exists y,prev,r,old.
   exact (conj W (conj Hit (proj1 (Pair _ _ _ _ W Hit) R))).
 move=> [y [prev [r [old [W [Hit R]]]]]]. exists r.
 split;last exact (proj2 (Pair _ _ _ _ W Hit) R).
 exists y,prev. exact (conj W (launched _ _ _ Hit)).
Qed.
Theorem prior xs states prefix dropped l ref:
 RFObservation.logged choices initial xs states (prefix++dropped) ->
 (MemoryPayloadOutside.earlier (MemoryPayloadConflict.coincidence l ref) l dropped <->past_source l ref dropped).
Proof.
 move=> Log.
 have Data:forall y prev r old,TLBWalkLink.written l dropped=Some(y,prev) ->
    scan update prev=Some(r,old) ->Store.acc 3605%num r=input old.
 { move=> y prev r old W Hit.
   rewrite as_scan in W. have [Cut _]:=cut _ _ _ _ W.
   have P:=Log. rewrite Cut catA in P.
   have [q [st Earlier]]:=MemoryPayloadLatest.after choices initial xs states
      (prefix++offset (TLBPairedQueue.accepted l) dropped) (y::prev) P.
   have E:=bus q st [::y] prev r old [::] ltac:(by rewrite cats0) Hit.
   by rewrite cats0 in E. }
 split.
 - move=> [y [prev [r [W [Begin [Tag Same]]]]]].
   have [old Hit]:=scanned _ _ Begin.
   exists y,prev,r,old. refine (conj W (conj Hit (conj Tag _))).
   rewrite /MemoryPayloadConflict.coincidence /MemoryPayloadConflict.page_input
     (Data _ _ _ _ W Hit) (index _ _ Tag) in Same. exact Same.
 move=> [y [prev [r [old [W [Hit [Tag Same]]]]]]].
 exists y,prev,r. refine (conj W (conj (launched _ _ _ Hit) (conj Tag _))).
 rewrite /MemoryPayloadConflict.coincidence /MemoryPayloadConflict.page_input
   (Data _ _ _ _ W Hit) (index _ _ Tag). exact Same.
Qed.
End Trace.
Print Assumptions prior.
Print Assumptions now.
End MemoryPayloadHistory.
