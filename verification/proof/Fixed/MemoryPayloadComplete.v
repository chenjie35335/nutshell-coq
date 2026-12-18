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
From NutFixed Require Import MemoryDataAddressReference MemoryPayloadBlend MemoryPayloadPick
 MemoryPayloadObserved MemoryPayloadRoute MemoryPayloadBus MemoryPayloadAccept.
From NutFixed Require Import MemoryPayloadConsumed MemoryPayloadLeaves MemoryPayloadSelected.
From NutFixed Require Import MemoryPayloadResolved MemoryPayloadFlags MemoryPayloadOctet.
Module MemoryPayloadComplete.
Import ActualFlatEdgeView TLBAddressQueueMemory.TLBAddressQueueMemory CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 MemoryPayloadFlags MemoryPayloadLeaves MemoryPayloadResolved.
Local Notation response:=MemoryPayloadObserved.response.
Local Notation parent:=MemoryPayloadConsumed.parent.
Local Notation witness:=TLBWalkLink.witness.
Local Notation selected:=TLBReadMuxGeneral.TLBReadMuxGeneral.selected.
Lemma visited q0 q1 q2:walk q0 q1 q2<>from_nat 2 3 ->
 leaf (match parent (walk q0 q1 q2) with Level0=>q0 | Level1=>q1 | Level2=>q2 end).
Proof.
 rewrite /walk. case A:(leaf q0);first by move=> _;exact A.
 case:(through q0);last by move=> Wrong;exfalso;apply Wrong.
 case B:(leaf q1);first by move=> _;exact B.
 case C0:(through q1 && leaf q2);last by move=> Wrong;exfalso;apply Wrong.
 move=> _. exact (proj2 (andP C0)).
Qed.
Lemma ready s past:height s past<>from_nat 2 3 ->
 MemoryPayloadPick.valid (entry s past).
Proof.
 move=> H. have K:=visited (response Level0 s past) (response Level1 s past) (response Level2 s past) H.
 have Selected:leaf (entry s past).
 { rewrite /entry. change (leaf (match parent (height s past) with
   |Level0=>response Level0 s past |Level1=>response Level1 s past |Level2=>response Level2 s past end)=true) in K.
   by case:(parent (height s past)) in K |- *. }
 have /andP[Good _]:=Selected.
 rewrite /bad negb_or in Good. have /andP[Valid _]:=Good.
 rewrite negbK /MemoryPayloadOctet.octet /entry MemoryPayloadConsumed.width in Valid.
 exact Valid.
Qed.
Theorem active s past:height s past<>from_nat 2 3 ->
 MemoryPayloadConsumed.consumed (parent (height s past)) s past (entry s past).
Proof.
 move=> H. have Valid:=ready _ _ H.
 rewrite /entry /MemoryPayloadObserved.response in Valid |- *.
 unfold MemoryPayloadConsumed.consumed.
 case W:(witness (parent (height s past)) s past)=>[[y prev]|] in Valid |- *;last discriminate.
 case K:(selected y) in Valid |- *;last discriminate.
 exists y,prev. exact (conj Logic.eq_refl (conj K Logic.eq_refl)).
Qed.
Print Assumptions active.
End MemoryPayloadComplete.
