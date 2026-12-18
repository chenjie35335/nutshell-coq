From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerSnapshot
 RFPortObservation TLBAddressRunScope TLBAddressQueueMemory MemoryPayloadReference ResetExecution.
From NutFixed Require Import MemoryPayloadReplay MemoryPayloadTraverse MemoryPayloadLaunch
 RFPortJointClearHistory RFPortJointWalkFinal RFPortJointSatpVisible CSRPortResetWarm.
From NutFixed Require Import MemoryPayloadReplayEndpoint MemoryPayloadDifference.
Module MemoryPayloadMinimal.
Import TLBAddressQueueMemory.TLBAddressQueueMemory ActualFlatEdgeView ActualRegisterLane
 CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Local Opaque MemoryPayloadReference.arm MemoryPayloadTraverse.visited MemoryPayloadReplay.source MemoryPayloadDifference.difference.
Local Notation gate:=CheckerRows.CheckerRows.enabled.
Local Notation test:=TLBAddressRunScope.check.
Local Notation pick:=MemoryPayloadReference.arm.
Local Notation core:=RFJointSatpLedger.core.
Local Notation spec:=RFJointSatpLedger.spec.
Local Notation fields:=MemoryPayloadReplayEndpoint.fields.
(* No test on an absent observation or on an unselected reference arm.
   Both are impossible at the unchanged generated enable. *)
Definition mismatch l stores:bool:=
 match stores with
 |[::]=>false
 |ref::past=>match pick l ref with
   |Some a=>MemoryPayloadDifference.difference core (spec past) l ref past (Store.acc a ref)
   |None=>false end end.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Local Notation tick:=(R.observation_phase inputs).
Local Notation final:=(C.final_state result).
Definition failure l:=exists state stores,
 C.state_at [::] final=Some state /\ RFObservation.actual_log choices inputs result stores /\
 gate (test l) choices tick state /\ mismatch l stores=true.
Lemma reduce l initial stores state:
 ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) final stores ->
 C.state_at [::] final=Some state ->gate (test l) choices tick state ->
 (fields l stores <->mismatch l stores=false).
Proof.
 move=> Init Log Root On.
 have [st [te Snap]]:=S.observed _ _ _ Run.
 rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst state.
 have Last:=TLBAddressRunScope.last_store _ _ _ _ _ Log.
 destruct stores as [|y past].
 - change (final=initial) in Last. rewrite -Last in Init.
   exact (False_rect _ (MemoryPayloadReplayEndpoint.quiet Snap l
      (proj1 (CSRPortResetWarm.CSRPortResetWarm.startup _ _ _ Init)) On)).
 have Y:y=C.current_values st:=Last st (S.root Snap). subst y.
 have [_ [a [g [Arm _]]]]:=MemoryPayloadReference.issuer Snap l On.
 have Clear:=RFJointClearHistory.no_abort _ _ _ Init Along (RFJointWalkFinal.page _ _ _ Init Along).
 have Close:samples inputs=cat (samples inputs) [::] by rewrite cats0.
 have Active:=MemoryPayloadLaunch.history choices inputs initial Init Along _ _ _ Log _ Close.
 have Visited:=MemoryPayloadTraverse.actual Snap _ initial (samples inputs) past Init Log l On.
 have E:=MemoryPayloadDifference.exact_fields core (spec past) l (C.current_values st) past
   (Store.acc a (C.current_values st)) choices inputs initial Init Along Clear
   (samples inputs) final [::] Log Close Active.
 cbn [MemoryPayloadReplayEndpoint.fields mismatch]. rewrite Arm.
 split;[move=> [_ H];exact (proj2 E H)|move=> H;exact (conj Visited (proj1 E H))].
Qed.
Theorem exact_failure l:CheckerRows.CheckerRows.property (test l) choices tick final <-> ~failure l.
Proof.
 refine (iff_trans (MemoryPayloadReplayEndpoint.exact_scope _ _ _ Run Along l) _).
 split.
 - move=> H [state [stores [Root [[initial [Init Log]] [On Diff]]]]].
   have E:=proj1 (reduce _ _ _ _ Init Log Root On) (H _ _ _ Init Log Root On).
   by rewrite E in Diff.
 move=> NoneSeen initial stores state Init Log Root On.
 apply (proj2 (reduce _ _ _ _ Init Log Root On)).
 case Diff:(mismatch l stores);last reflexivity.
 exfalso. apply NoneSeen. exists state,stores.
 exact (conj Root (conj (ex_intro _ initial (conj Init Log)) (conj On Diff))).
Qed.
Theorem iff78:lo_assert_backend_wbu_checker_checker_assert_9_78 choices tick final <-> ~failure Level2.
Proof. exact (exact_failure Level2). Qed.
Theorem iff79:lo_assert_backend_wbu_checker_checker_assert_8_79 choices tick final <-> ~failure Level1.
Proof. exact (exact_failure Level1). Qed.
Theorem iff80:lo_assert_backend_wbu_checker_checker_assert_7_80 choices tick final <-> ~failure Level0.
Proof. exact (exact_failure Level0). Qed.
End Run.
Print Assumptions iff78.
Print Assumptions iff79.
Print Assumptions iff80.
End MemoryPayloadMinimal.
