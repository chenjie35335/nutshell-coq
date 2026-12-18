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
From NutFixed Require Import MemoryPayloadTraverse TLBAddressFields TLBAddressCanonicalFields.
Module MemoryPayloadBounds.
Import ActualFlatEdgeView TLBAddressQueueMemory.TLBAddressQueueMemory CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Local Notation witness:=TLBWalkLink.witness.
Local Notation selected:=TLBReadMuxGeneral.TLBReadMuxGeneral.selected.
Local Notation response:=MemoryPayloadObserved.response.
Local Notation replay:=MemoryPayloadRoute.replay.
Local Notation through:=MemoryPayloadLeaves.through.
Local Notation test:=TLBAddressRunScope.check.
Local Notation ppn:=TLBAddressFields.ppn.
Lemma root_slice x:high 24 (ppn true x)=extract 43 20 x.
Proof.
 change (high 24 (high 44 (low 44 x))=high 24 (low 44 x)).
 exact (high_high _ (Logic.eq_refl true:24<=44)).
Qed.
Lemma child_slice x:high 24 (ppn false (C.fit (Fuint 64) x))=extract 53 30 x.
Proof.
 rewrite fit_uint_low.
 change (high 24 (high 44 (low 54 (low 64 x)))=high 24 (low 54 x)).
 by rewrite (high_high _ (Logic.eq_refl true:24<=44)) (low_low _ (Logic.eq_refl true:54<=64)).
Qed.
Definition bounded l s past:=exists y prev,witness l s past=Some(y,prev) /\ selected y=true /\
 through (C.fit (Fuint 64) (replay prev)) /\ extract 53 30 (replay prev)=zeros 24.
Lemma child l s past:MemoryPayloadTraverse.parent l s past ->
 high 24 (ppn false (response l s past))=zeros 24 ->bounded l s past.
Proof.
 move=> [T [y [prev [W [K Value]]]]] H.
 rewrite Value child_slice in H. rewrite Value in T.
 exists y,prev. exact (conj W (conj K (conj T H))).
Qed.
Definition range l s past:=match l with
 |Level0=>extract 43 20 (Store.acc 21029%num s)=zeros 24
 |Level1=>bounded Level0 s past
 |Level2=>bounded Level1 s past end.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Local Notation tick:=(R.observation_phase inputs).
Local Notation final:=(C.final_state result).
Definition required l:=forall initial past state,
 ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) final (C.current_values state::past) ->
 C.state_at [::] final=Some state -> CheckerRows.CheckerRows.enabled (test l) choices tick state ->
 range l (C.current_values state) past.
Theorem necessary l:CheckerRows.CheckerRows.property (test l) choices tick final ->required l.
Proof.
 move=> Check initial past state Init Log Root On.
 have Upper:=TLBAddressRunScope.checked_upper _ _ _ Run l state Root Check On.
 have [st [te Snap]]:=S.observed _ _ _ Run.
 rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst state.
 have [_ [a [g [_ [_ [_ Word]]]]]]:=MemoryPayloadReference.issuer Snap l On.
 have P:size (MemoryPayloadReference.page l (C.current_values st))=44.
 { destruct l;rewrite /MemoryPayloadReference.page /TLBWalkLink.page /ppn size_extract;reflexivity. }
 have J:size (TLBAddressFields.vpn_index (MemoryPayloadReference.n l)
   (Store.acc a (C.current_values st)))=9.
 { destruct l;rewrite /MemoryPayloadReference.n /TLBAddressFields.vpn_index size_extract;reflexivity. }
 have Page:=MemoryPayloadObserved.projected choices _ initial _ _ _ _ Init Log _ Logic.eq_refl l.
 rewrite Word /MemoryPayloadReference.source /TLBAddressFields.ref_addr
    (TLBAddressCanonicalFields.TLBAddressCanonicalFields.page_address _ _ P J) Page in Upper.
 have Parents:=MemoryPayloadTraverse.actual Snap _ initial _ _ Init Log l On.
 destruct l.
 - exact (child _ _ _ (proj2 Parents) Upper).
 - exact (child _ _ _ Parents Upper).
 exact (Logic.eq_trans (Logic.eq_sym (root_slice _)) Upper).
Qed.
Theorem bound78:lo_assert_backend_wbu_checker_checker_assert_9_78 choices tick final ->required Level2.
Proof. exact (necessary Level2). Qed.
Theorem bound79:lo_assert_backend_wbu_checker_checker_assert_8_79 choices tick final ->required Level1.
Proof. exact (necessary Level1). Qed.
Theorem bound80:lo_assert_backend_wbu_checker_checker_assert_7_80 choices tick final ->required Level0.
Proof. exact (necessary Level0). Qed.
End Run.
Print Assumptions bound78.
Print Assumptions bound79.
Print Assumptions bound80.
End MemoryPayloadBounds.
