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
From NutFixed Require Import MemoryPayloadConsumed MemoryPayloadLeaves MemoryPayloadReference
 MemoryPayloadProceed MemoryPayloadParents MemoryPayloadSource.
Module MemoryPayloadTraverse.
Import ActualFlatEdgeView TLBAddressQueueMemory.TLBAddressQueueMemory CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone MemoryPayloadLeaves MemoryPayloadProceed.
Local Notation witness:=TLBWalkLink.witness.
Local Notation selected:=TLBReadMuxGeneral.TLBReadMuxGeneral.selected.
Local Notation response:=MemoryPayloadObserved.response.
Definition parent l s past:=through (response l s past) /\
 MemoryPayloadConsumed.consumed l s past (response l s past).
Definition visited l s past:=match l with
 |Level0=>True
 |Level1=>parent Level0 s past
 |Level2=>parent Level0 s past /\ parent Level1 s past end.
Lemma used l s past:through (response l s past) ->parent l s past.
Proof.
 move=> H. split;first exact H.
 rewrite /MemoryPayloadObserved.response in H |- *.
 unfold MemoryPayloadConsumed.consumed.
 case W:(witness l s past)=>[[y prev]|] in H |- *;last discriminate H.
 case K:(selected y) in H |- *;last discriminate H.
 exists y,prev. exact (conj Logic.eq_refl (conj K Logic.eq_refl)).
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Variables (init:C.sample) (initial:C.circuit_state) (xs:seq C.sample) (past:seq Store.t).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial.
Hypothesis Log:RFObservation.logged choices initial xs states (s::past).
Theorem actual l:CheckerRows.CheckerRows.enabled (TLBAddressRunScope.check l) choices phase state ->
 visited l s past.
Proof.
 move=> On. have [_ [a [g [Arm _]]]]:=MemoryPayloadReference.issuer snap l On.
 have A:Store.acc 11608%num s=response Level0 s past:=
   MemoryPayloadObserved.word choices init initial xs states s past Init Log Level0.
 have B:Store.acc 11607%num s=response Level1 s past:=
   MemoryPayloadObserved.word choices init initial xs states s past Init Log Level1.
 destruct l.
 - have H:=MemoryPayloadParents.arm0_steps snap a Arm.
   rewrite /steps A B in H. have /andP[P Q]:=H.
   exact (conj (used _ _ _ P) (used _ _ _ Q)).
 - have H:=MemoryPayloadParents.arm1_steps snap a Arm.
   rewrite /steps A in H. exact (used _ _ _ H).
 exact I.
Qed.
End Runtime.
Print Assumptions actual.
End MemoryPayloadTraverse.
