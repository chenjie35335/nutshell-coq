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
Module MemoryPayloadOutside.
Import TLBAddressQueueMemory.TLBAddressQueueMemory ActualFlatEdgeView ActualRegisterLane
 CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples MemoryPayloadReceipt.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Local Notation launch:=TLBWalkLink.launch.
Local Notation witness:=TLBWalkLink.witness.
Local Notation written:=TLBWalkLink.written.
Local Notation page:=MemoryPayloadPortTag.page.
Local Notation tag:=MemoryPayloadCountdown.tag.
Section History.
Variable same:Store.t ->Prop.
Lemma skipped l span past:written l span=None ->
 written l (span++past)=written l past.
Proof.
 elim:span=>[|x span IH];first by [].
 cbn [cat TLBWalkLink.written]. case:(TLBPairedQueue.accepted l x);first discriminate. exact IH.
Qed.
Definition earlier l dropped:Prop:=
 exists y previous r,written l dropped=Some(y,previous) /\
 launch previous=Some r /\ tag r=page l /\ same r.
Theorem characterize choices init first final xs ref span dropped l:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some first ->
 RFObservation.logged choices first xs final (ref::span++dropped) ->
 witness l ref span=None ->
 ((exists r,(exists y previous,witness l ref (span++dropped)=Some(y,previous) /\
   launch previous=Some r) /\ same r) <-> earlier l dropped).
Proof.
 move=> Init Log. unfold TLBWalkLink.witness.
 case Empty:(TLBPairedQueue.empty l ref);first discriminate.
 move=> Miss. rewrite (skipped l span dropped Miss).
 split.
 - move=> [r [[y [previous [W Sent]]] Same]].
   exists y,previous,r. refine (conj W (conj Sent (conj _ Same))).
   rewrite as_scan in W. have [Cut Taken]:=cut _ _ _ _ W.
   rewrite Cut catA in Log.
   have [found [Start Value]]:=MemoryPayloadTagHistory.accepted choices _ first Init xs final
     (ref::span++offset (TLBPairedQueue.accepted l) dropped) y previous l Log Taken.
   rewrite Sent in Start. injection Start as Eq. subst found. exact Value.
 move=> [y [previous [r [W [Sent [_ Same]]]]]].
 exists r. split;last exact Same. exists y,previous. exact (conj W Sent).
Qed.
End History.
Print Assumptions characterize.
End MemoryPayloadOutside.
