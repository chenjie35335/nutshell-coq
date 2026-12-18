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
From NutFixed Require Import MemoryPayloadAddress MemoryPayloadDestination MemoryPayloadLivePage MemoryPayloadResolved
 MemoryPayloadLimited MemoryPayloadPhysical.
Module MemoryPayloadTranslate.
Import ActualFlatEdgeView LoRunPrefixSamples.LoRunPrefixSamples CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 MemoryDataAddressReference.MemoryDataAddressReference MemoryPayloadResolved.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Local Notation va:=MemoryPayloadAddress.operands.
Local Notation good:=MemoryPayloadDestination.success.
Definition result r s past:=
 if is_zero (Store.acc (translation r) s) then va r s else
 if good r s then zext 20 (MemoryPayloadLimited.field (height s past) (entry s past) (va r s))
 else va r s.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Variables (init:C.sample) (initial:C.circuit_state) (xs:seq C.sample) (past:seq Store.t).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial.
Hypothesis Log:RFObservation.logged choices initial xs states (s::past).
Theorem actual r:List.In r (st++ld) ->MemoryPayloadAddress.chosen r s=result r s past.
Proof.
 move=> Member.
 rewrite /MemoryPayloadAddress.chosen /result (MemoryPayloadDestination.forwarded snap _ Member).
 case:(is_zero (Store.acc (translation r) s));first reflexivity.
 case Good:(good r s);last reflexivity.
 have Found:=MemoryPayloadLivePage.valid snap _ Member Good.
 have [H E]:=MemoryPayloadResolved.actual snap init initial xs past Init Log r Member.
 have W:size (va r s) = 64 by rewrite /MemoryPayloadAddress.operands /effective fit_uint_low size_low.
 by rewrite /MemoryPayloadDestination.page (MemoryPayloadDestination.same_entry snap _ Member) H (E Found)
   (MemoryPayloadLimited.restricted _ _ _ W).
Qed.
End Runtime.
Print Assumptions actual.
End MemoryPayloadTranslate.
