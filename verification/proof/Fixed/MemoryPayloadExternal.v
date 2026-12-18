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
From NutFixed Require Import MemoryPayloadHistory MemoryPayloadGeneration MemoryPayloadWalk MemoryPayloadWalkStep RFPortJointBusyHistory RFPortJointHitPins RFPortJointWindow MemoryPayloadRoute ResetExecution CheckerWiring.
Module MemoryPayloadExternal.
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
Local Notation input:=MemoryPayloadRoute.replay.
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
Definition past_source (satp:seq Store.t->bits) l ref dropped:Prop:=
 exists y previous r old,TLBWalkLink.written l dropped=Some(y,previous) /\
 scan update previous=Some(r,old) /\ tag r=MemoryPayloadPortTag.page l /\
 let origin:=if starts r then satp old else input old in
 (low 20 (TLBAddressFields.ppn (starts r) origin)=low 20 (page l ref) /\
 high 24 (page l ref)=zeros 24) /\
 match MemoryPayloadReference.arm l ref with
 |Some a=>vpn (depth l) (MemoryPayloadWalk.address r)=vpn (depth l) (Store.acc a ref)
 |None=>False end.
Section Trace.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (initial:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs initial.
Theorem now xs states ref span rest l:
 RFObservation.logged choices initial xs states (ref::span++rest) ->
 (MemoryPayloadHistory.local_source l ref span rest <-> local_source l ref span rest).
Proof.
 move=> Log.
 have Data:forall y previous r old,witness l ref span=Some(y,previous) ->
   scan update previous=Some(r,old) ->
   MemoryPayloadBus.returned (old++rest)=input (old++rest).
 { move=> y previous r old W Hit.
   have [Cut _]:=witnessed _ _ _ _ _ W.
   have [E _]:=cut _ _ _ _ Hit.
   have P:=Log. rewrite Cut -catA E -catA catA in P.
   have [q [st Earlier]]:=MemoryPayloadLatest.after choices initial xs states
      (ref::gap l ref span y++offset update previous) (r::old++rest) P.
   have [p [prev [i [v [Before _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Earlier.
   exact (MemoryPayloadRoute.recorded _ _ _ _ _ Before). }
 split;move=> [y [prev [r [old [W [Hit R0]]]]]];exists y,prev,r,old;refine (conj W (conj Hit _)).
 - rewrite /MemoryPayloadHistory.current (Data _ _ _ _ W Hit) in R0. exact R0.
 by rewrite /MemoryPayloadHistory.current (Data _ _ _ _ W Hit).
Qed.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Clear:RFJointBusyHistory.no_abort choices inputs initial.
Variable satp:seq Store.t->bits.
Hypothesis Core:forall p st r old,RFObservation.logged choices initial p st (r::old) ->
 Store.acc 3603%num r=satp old.
Theorem prior xs states prefix dropped l ref:
 RFObservation.logged choices initial xs states (prefix++dropped) ->
 (forall r,List.In r (prefix++dropped) -> update r -> MemoryPayloadWalkStep.visible r) ->
 forall rest,samples inputs=xs++rest ->
 (MemoryPayloadHistory.past_source l ref dropped <->past_source satp l ref dropped).
Proof.
 move=> Log All rest Split.
 have Data:forall y prev r old,TLBWalkLink.written l dropped=Some(y,prev) ->
    scan update prev=Some(r,old) ->
    Store.acc 3603%num r=satp old /\ MemoryPayloadBus.returned old=input old /\
    vpn (depth l) (Store.acc 3621%num r)=vpn (depth l) (MemoryPayloadWalk.address r).
 { move=> y prev r old W Hit. rewrite as_scan in W.
   have [Cut _]:=cut _ _ _ _ W. have [E Fire]:=cut _ _ _ _ Hit.
   pose front:=prefix++offset (TLBPairedQueue.accepted l) dropped++y::offset update prev.
   have Whole:prefix++dropped=front++r::old.
   { rewrite /front -!catA.
     exact (f_equal (cat prefix) (Logic.eq_trans Cut
       (f_equal (fun t=>offset (TLBPairedQueue.accepted l) dropped++y::t) E))). }
   have P:=Log. rewrite Whole in P.
   have [q [st Earlier]]:=MemoryPayloadLatest.after choices initial xs states front (r::old) P.
   have [p [prev0 [i [v [Before _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Earlier.
   split;first exact (Core _ _ _ _ Earlier).
   split;first exact (MemoryPayloadRoute.recorded _ _ _ _ _ Before).
   have In:List.In r (prefix++dropped).
   { rewrite Whole. apply List.in_or_app. by right;left. }
   have VA:=MemoryPayloadGeneration.virtual choices inputs initial Init Along Clear
      _ _ _ Log _ Split _ In (All _ In Fire).
   have K:depth l = 2 \/ depth l = 1 \/ depth l = 0.
   { destruct l;cbn [MemoryPayloadReference.n];tauto. }
   by rewrite VA -!(TLBAddressFields.displaced _ _ K) CheckerWiring.fitted_twice. }
 split;move=> [y [prev [r [old [W [Hit [Tag Same]]]]]]];exists y,prev,r,old;
    refine (conj W (conj Hit (conj Tag _)));have [Root [Value VA]]:=Data _ _ _ _ W Hit.
 - by rewrite Root Value VA in Same.
 by rewrite Root Value VA.
Qed.
End Trace.
Print Assumptions now.
Print Assumptions prior.
End MemoryPayloadExternal.
