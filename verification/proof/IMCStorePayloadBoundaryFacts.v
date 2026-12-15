From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MemoryStoreAllNarrowCompatibleSupport ReferenceMemoryZeroStore MemoryZeroStoreInstruction.
Module IMCStorePayloadBoundaryFacts.
Theorem compatible_ordinary choices k states tokens stores older inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 MemoryStoreAllNarrowCompatibleSupport.MemoryStoreAllNarrowCompatibleSupport.compatible_store(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 exists n,n<4 /\MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern n(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 match n with
 |0=>extract 7 0(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=zeros 8
 |1=>extract 15 0(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=zeros 16
 |2=>extract 31 0(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=zeros 32
 |_=>True end.
Proof.
 move=>History[SD|[[Ordinary Field]|[[SB Byte]|[[SH Half]|[SW Word]]]]].
 - exists 3. exact(conj(erefl true)(conj SD I)).
 - have Low:=MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_low_two _ Ordinary.
   have Zero:=ReferenceMemoryZeroStore.ReferenceMemoryZeroStore.same_history_zero_getter choices k states tokens stores older inputs view History Low Field.
   destruct Ordinary as[n[Bound Pattern]]. exists n. split;first exact Bound. split;first exact Pattern.
   rewrite Zero. destruct n as[|[|[|[|n]]]];try discriminate Bound;reflexivity.
 - exists 0. exact(conj(erefl true)(conj SB Byte)).
 - exists 1. exact(conj(erefl true)(conj SH Half)).
 - exists 2. exact(conj(erefl true)(conj SW Word)).
Qed.
End IMCStorePayloadBoundaryFacts.
