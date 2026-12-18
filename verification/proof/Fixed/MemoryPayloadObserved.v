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
From NutFixed Require Import TLBWalkSource MemoryPayloadAbsent MemoryPayloadExternal.
Module MemoryPayloadObserved.
Import TLBAddressQueueMemory.TLBAddressQueueMemory ActualFlatEdgeView ActualRegisterLane
 CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples MemoryPayloadReceipt.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Local Notation selected:=TLBReadMuxGeneral.TLBReadMuxGeneral.selected.
Local Notation witness:=TLBWalkLink.witness.
Local Notation tag:=MemoryPayloadCountdown.tag.
Local Notation tier:=MemoryPayloadConflict.tier.
Local Notation depth:=MemoryPayloadReference.n.
Local Notation vpn:=TLBAddressFields.vpn_index.
Local Notation starts:=TLBAddressPath.start.
Local Notation input:=MemoryPayloadRoute.replay.
Definition response l ref past:=
 match witness l ref past with
 |Some(y,prev)=>if selected y then TLBPairedQueue.fit (input prev) else zeros 64
 |None=>zeros 64 end.
Definition page root l ref past:=match l with
 |Level0=>TLBAddressFields.ppn true root
 |Level1=>TLBAddressFields.ppn false (response Level0 ref past)
 |Level2=>TLBAddressFields.ppn false (response Level1 ref past) end.
Section Trace.
Variables (choices:F.invalid_choices) (init:C.sample) (initial:C.circuit_state) (xs:seq C.sample)
 (states:C.circuit_state) (ref:Store.t) (past:seq Store.t).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial.
Hypothesis Log:RFObservation.logged choices initial xs states (ref::past).
Theorem word l:TLBWalkLink.port_data l ref=response l ref past.
Proof.
 have E:=TLBWalkSource.logged _ _ _ _ _ _ _ l Init Log.
 rewrite TLBWalkLink.captured in E. unfold response.
 case W:(witness l ref past)=>[[y prev]|] in E |- *;last exact (f_equal (@snd bits bits) E).
 cbn [TLBWalkLink.from_witness] in E. unfold TLBWalkSource.response in E.
 case Sel:(selected y) in E |- *;last exact (f_equal (@snd bits bits) E).
 have Seen:exists p st,RFObservation.logged choices initial p st (y::prev).
 { unfold TLBWalkLink.witness in W.
   case Empty:(TLBPairedQueue.empty l ref) in W.
   - injection W as Y P. subst y prev. by exists xs,states.
   rewrite as_scan in W. have [Cut _]:=cut _ _ _ _ W.
   have H:=Log. rewrite Cut in H.
   exact (MemoryPayloadLatest.after choices initial xs states
     (ref::offset (TLBPairedQueue.accepted l) past) (y::prev) H). }
 have [p [st Earlier]]:=Seen.
 rewrite -(MemoryPayloadRoute.received choices _ initial _ _ _ _ Init Earlier).
 exact (f_equal (@snd bits bits) E).
Qed.
Variable root:bits.
Hypothesis Root:Store.acc 21029%num ref=root.
Theorem projected l:MemoryPayloadReference.page l ref=page root l ref past.
Proof.
 destruct l;unfold MemoryPayloadReference.page,page. - unfold TLBWalkLink.page. by rewrite word. - unfold TLBWalkLink.page. by rewrite word. by rewrite Root.
Qed.
End Trace.
Section Fields.
Variables (root va:bits) (l:level) (ref:Store.t) (past:seq Store.t).
Local Notation ppn:=(page root l ref past).
Definition blank:=ppn=zeros 44 /\ vpn (depth l) va=zeros 9.
Definition local_source span rest:Prop:=
 exists y previous r old,witness l ref span=Some(y,previous) /\
 scan update previous=Some(r,old) /\
 let origin:=if starts r then root else input (old++rest) in
 (low 20 (TLBAddressFields.ppn (starts r) origin)=low 20 ppn /\ high 24 ppn=zeros 24) /\
 (TLBPairedQueue.empty l ref=true ->tier r<>depth l ->vpn (tier r) va=vpn (depth l) va).
Definition past_source (satp:seq Store.t->bits) dropped:Prop:=
 exists y previous r old,TLBWalkLink.written l dropped=Some(y,previous) /\
 scan update previous=Some(r,old) /\ tag r=MemoryPayloadPortTag.page l /\
 let origin:=if starts r then satp old else input old in
 (low 20 (TLBAddressFields.ppn (starts r) origin)=low 20 ppn /\ high 24 ppn=zeros 24) /\
 vpn (depth l) (MemoryPayloadWalk.address r)=vpn (depth l) va.
Theorem reduce a:MemoryPayloadReference.arm l ref=Some a ->
 Store.acc a ref=va ->Store.acc 21029%num ref=root ->MemoryPayloadReference.page l ref=ppn ->
 (MemoryPayloadAbsent.blank l ref <->blank) /\
 (forall span rest,MemoryPayloadExternal.local_source l ref span rest <->local_source span rest) /\
 (forall satp dropped,MemoryPayloadExternal.past_source satp l ref dropped <->past_source satp dropped).
Proof.
 move=> Arm VA Root Page.
 split;first by rewrite /MemoryPayloadAbsent.blank Arm VA Page.
 split.
 - move=> span rest. by rewrite /MemoryPayloadExternal.local_source /MemoryPayloadExternal.current Arm VA Page Root.
 move=> satp dropped. by rewrite /MemoryPayloadExternal.past_source Arm VA Page.
Qed.
End Fields.
Print Assumptions projected.
Print Assumptions reduce.
End MemoryPayloadObserved.
