From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerSnapshot
 RFPortObservation TLBAddressRunScope TLBAddressQueueMemory RFPortStorage
 MemoryPayloadReference RFPortJointHitPins RFPortJointWindow ResetExecution CheckerWiring.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import MemoryPayloadReplay MemoryPayloadTraverse MemoryPayloadLaunch MemoryPayloadRespond CSRPortPhysical CSRPortData
 RFPortJointClearHistory RFPortJointWalkFinal RFPortJointSatpVisible
 CSRPortResetWarm CSRPortResetFacts EventPortCommit.
Module MemoryPayloadReplayEndpoint.
Import TLBAddressQueueMemory.TLBAddressQueueMemory ActualFlatEdgeView ActualRegisterLane
 CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Local Opaque MemoryPayloadReference.arm MemoryPayloadTraverse.visited MemoryPayloadReplay.source.
Local Notation gate:=CheckerRows.CheckerRows.enabled.
Local Notation test:=TLBAddressRunScope.check.
Local Notation boundary:=TLBAddressRunScope.boundary.
Local Notation pick:=MemoryPayloadReference.arm.
Local Notation core:=RFJointSatpLedger.core.
Local Notation spec:=RFJointSatpLedger.spec.
Lemma quiet {choices phase states st te}(snap:S.snapshot choices phase states st te) l:
 CSRPortResetWarm.CSRPortResetWarm.idle states -> gate (test l) choices phase st ->False.
Proof.
 move=> Idle On.
 have Zero:=CSRPortResetFacts.CSRPortResetFacts.rooted snap (Idle st (S.root snap)).
 have [Live _]:=MemoryPayloadReference.issuer snap l On.
 rewrite (CheckerWiring.path_value snap _ _ _ _ EventPortCommit.EventPortCommit.ref_valid)
    (MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit _ _ Zero) in Live. discriminate Live.
Qed.
Definition fields l stores:Prop:=
 match stores with
 |[::]=>False
 |ref::past=>MemoryPayloadTraverse.visited l ref past /\ match pick l ref with
   |Some a=>MemoryPayloadReplay.source core (spec past) l ref past (Store.acc a ref)
   |None=>False end end.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Local Notation tick:=(R.observation_phase inputs).
Local Notation final:=(C.final_state result).
Definition scope l:=forall initial stores state,
 ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) final stores ->
 C.state_at [::] final=Some state -> gate (test l) choices tick state ->
 fields l stores.
Lemma core_history initial:ProtocolRun.initial_run choices inputs initial ->
 forall p st r old,RFObservation.logged choices initial p st (r::old) ->
 Store.acc 3603%num r=core old.
Proof.
 move=> Init p st r old Seen.
 have [q [prev [i [v [Tail [Eq [_ Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Seen.
 have [_ [_ [_ [state [Root [[A _] _]]]]]]:=RFJointSatpLedger.history _ _ _ _ _ _ Init Tail.
 rewrite Eq (RFJointHitPins.satp (RFStorage.snapshot v)) (proj1 (RFJointSatpLedger.carry v Eval state Root)) A.
 exact (Logic.eq_sym (RFJointSatpLedger.canon _ (RFJointSatpLedger.core_size _))).
Qed.
Lemma spec_history initial past state te (snap:S.snapshot choices tick final state te):
 ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) final (C.current_values state::past) ->
 Store.acc 21029%num (C.current_values state)=spec past.
Proof.
 move=> Init Log.
 have [p [prev [k [u [Tail [Y [_ Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [_ [_ [_ [prior [Root [[_ [_ B]] _]]]]]]:=RFJointSatpLedger.history _ _ _ _ _ _ Init Tail.
 refine (Logic.eq_trans (CSRPortPhysical.CSRPortPhysical.current snap CSRPortPhysical.CSRPortPhysical.RSatp) _).
 change (CSRPortData.CSRPortData.read (C.current_values state) 11069%num=spec past).
 rewrite /CSRPortData.CSRPortData.read Y (proj2 (proj2 (RFJointSatpLedger.carry u Eval prior Root))) B.
 exact (Logic.eq_sym (RFJointSatpLedger.canon _ (RFJointSatpLedger.spec_size _))).
Qed.
Lemma complete l initial stores state:
 ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) final stores ->
 C.state_at [::] final=Some state ->gate (test l) choices tick state ->
 (boundary l stores (C.current_values state) <->fields l stores).
Proof.
 move=> Init Log Root On.
 have [st [te Snap]]:=S.observed _ _ _ Run.
 rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst state.
 have Last:=TLBAddressRunScope.last_store _ _ _ _ _ Log.
 destruct stores as [|y past].
 - change (final=initial) in Last. rewrite -Last in Init.
   exact (False_rect _ (quiet Snap l (proj1 (CSRPortResetWarm.CSRPortResetWarm.startup _ _ _ Init)) On)).
 have Y:y=C.current_values st:=Last st (S.root Snap). subst y.
 have [_ [a [g [Arm _]]]]:=MemoryPayloadReference.issuer Snap l On.
 have RootWord:=spec_history _ _ _ _ Snap Init Log.
 have Clear:=RFJointClearHistory.no_abort _ _ _ Init Along (RFJointWalkFinal.page _ _ _ Init Along).
 have Close:samples inputs=cat (samples inputs) [::] by rewrite cats0.
 have Active:=MemoryPayloadLaunch.history choices inputs initial Init Along _ _ _ Log _ Close.
 have Read:=MemoryPayloadRespond.history choices inputs initial Init Along _ _ _ Log _ Close.
 have Visited:=MemoryPayloadTraverse.actual Snap _ initial (samples inputs) past Init Log l On.
 cbn [fields]. rewrite Arm.
 refine (iff_trans (MemoryPayloadReplay.exact_source choices inputs initial Init Along Clear core
   (core_history _ Init) Snap (samples inputs) past [::] Log Close Active Read l _ _ RootWord Arm On) _).
 split;[move=> H;exact (conj Visited H)|move=> [_ H];exact H].
Qed.
Theorem exact_scope l:CheckerRows.CheckerRows.property (test l) choices tick final <->scope l.
Proof.
 rewrite (TLBAddressRunScope.run_iff _ _ _ Run l).
 split;move=> H initial stores st Init Log Root On.
 - exact (proj1 (complete _ _ _ _ Init Log Root On) (H _ _ _ Init Log Root On)).
 exact (proj2 (complete _ _ _ _ Init Log Root On) (H _ _ _ Init Log Root On)).
Qed.
Theorem iff78:lo_assert_backend_wbu_checker_checker_assert_9_78 choices tick final <->scope Level2.
Proof. exact (exact_scope Level2). Qed.
Theorem iff79:lo_assert_backend_wbu_checker_checker_assert_8_79 choices tick final <->scope Level1.
Proof. exact (exact_scope Level1). Qed.
Theorem iff80:lo_assert_backend_wbu_checker_checker_assert_7_80 choices tick final <->scope Level0.
Proof. exact (exact_scope Level0). Qed.
End Run.
Print Assumptions iff78.
Print Assumptions iff79.
Print Assumptions iff80.
End MemoryPayloadReplayEndpoint.
