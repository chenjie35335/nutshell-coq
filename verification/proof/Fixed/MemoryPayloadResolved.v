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
Module MemoryPayloadResolved.
Import ActualFlatEdgeView TLBAddressQueueMemory.TLBAddressQueueMemory CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 MemoryDataAddressReference.MemoryDataAddressReference MemoryPayloadBlend MemoryPayloadPick LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Local Notation response:=MemoryPayloadObserved.response.
Local Notation parent:=MemoryPayloadConsumed.parent.
Definition height s past:=MemoryPayloadLeaves.walk (response Level0 s past) (response Level1 s past) (response Level2 s past).
Definition entry s past:=response (parent (height s past)) s past.
Section Trace.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Variables (init:C.sample) (initial:C.circuit_state) (xs:seq C.sample) (past:seq Store.t).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial.
Hypothesis Log:RFObservation.logged choices initial xs states (s::past).
Variable r:MemoryDataAddressReference.MemoryDataAddressReference.lane.
Local Notation h:=(Store.acc (off r 55%num) s).
Local Notation pte:=(Store.acc (off r 157%num) s).
Theorem actual:List.In r (st++ld) ->h=height s past /\ (h<>from_nat 2 3 ->pte=entry s past).
Proof.
 move=> Member.
 have Word:=MemoryPayloadObserved.word choices init initial xs states s past Init Log.
 have H:h=height s past.
 { rewrite (MemoryPayloadLeaves.actual snap _ Member).
   change (MemoryPayloadLeaves.walk (TLBWalkLink.port_data Level0 s)
    (TLBWalkLink.port_data Level1 s) (TLBWalkLink.port_data Level2 s)=height s past).
   by rewrite !Word. }
 split;first exact H.
 move=> Present.
 have Eq:=MemoryPayloadSelected.actual snap r Member Present.
 change (pte=C.fit (Fuint 64) (picked h (TLBWalkLink.port_data Level2 s)
    (TLBWalkLink.port_data Level1 s) (TLBWalkLink.port_data Level0 s))) in Eq.
 rewrite !Word H in Eq.
 rewrite Eq /entry /picked /MemoryPayloadConsumed.parent.
 case:(height s past==from_nat 2 2);first exact (MemoryPayloadConsumed.width _ _ _).
 case:(height s past==from_nat 2 1);exact (MemoryPayloadConsumed.width _ _ _).
Qed.
End Trace.
Print Assumptions actual.
End MemoryPayloadResolved.
