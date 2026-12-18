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
Module MemoryPayloadConsumed.
Import ActualFlatEdgeView TLBAddressQueueMemory.TLBAddressQueueMemory CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 MemoryDataAddressReference.MemoryDataAddressReference MemoryPayloadBlend MemoryPayloadPick LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Local Notation selected:=TLBReadMuxGeneral.TLBReadMuxGeneral.selected.
Local Notation witness:=TLBWalkLink.witness.
Local Notation replay:=MemoryPayloadRoute.replay.
Local Notation response:=MemoryPayloadObserved.response.
Definition parent h:=if h==from_nat 2 2 then Level0 else if h==from_nat 2 1 then Level1 else Level2.
Lemma width l ref past:C.fit (Fuint 64) (response l ref past)=response l ref past.
Proof.
 unfold MemoryPayloadObserved.response. case:(witness l ref past)=>[[y prev]|];last reflexivity.
 case:(selected y);last reflexivity.
 by rewrite /TLBPairedQueue.fit fit_idempotent.
Qed.
Definition consumed l ref past word:=exists y prev,
 witness l ref past=Some(y,prev) /\ selected y=true /\ word=C.fit (Fuint 64) (replay prev).
Section Trace.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Variables (init:C.sample) (initial:C.circuit_state) (xs:seq C.sample) (past:seq Store.t).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial.
Hypothesis Log:RFObservation.logged choices initial xs states (s::past).
Variable r:MemoryDataAddressReference.MemoryDataAddressReference.lane.
Local Notation h:=(Store.acc (off r 55%num) s).
Local Notation pte:=(Store.acc (off r 157%num) s).
Theorem actual:List.In r (st++ld) -> h<>from_nat 2 3 -> MemoryPayloadPick.valid pte ->
 pte=response (parent h) s past /\ consumed (parent h) s past pte.
Proof.
 move=> Member Height Valid.
 have Eq:=MemoryPayloadPick.consumed snap r Member Height Valid.
 change (pte=C.fit (Fuint 64) (picked h (TLBWalkLink.port_data Level2 s)
   (TLBWalkLink.port_data Level1 s) (TLBWalkLink.port_data Level0 s))) in Eq.
 rewrite !(MemoryPayloadObserved.word choices init initial xs states s past Init Log) in Eq.
 have Data:pte=response (parent h) s past.
 { rewrite Eq /picked /parent. case:(h==from_nat 2 2);first exact (width _ _ _).
   case:(h==from_nat 2 1);exact (width _ _ _). }
 split;first exact Data.
 rewrite Data /MemoryPayloadObserved.response in Valid |- *.
 unfold consumed.
 case W:(witness (parent h) s past)=>[[y prev]|] in Valid |- *;last discriminate.
 case K:(selected y) in Valid |- *;last discriminate.
 exists y,prev. exact (conj Logic.eq_refl (conj K Logic.eq_refl)).
Qed.
End Trace.
Print Assumptions actual.
End MemoryPayloadConsumed.
