From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution ResetExecution CheckerRows CheckerSnapshot CheckerWiring CSRTypePath PCPortRegisters CSRPortDecode.
From NutFixed Require Import PCPortQueue.
From NutFixed Require Import CSRPortEventQueueBanks CSRPortEventQueueRead CSRPortEventQueuePushTypes.
From NutFixed Require Import CSRPortEventQueuePush.
From NutFixed Require Import CSRPortEventQueueStep CSRPortQueueCursor.
From NutFixed Require Import RFPortObservation RFPortCSRHistory CSRPortHistoryExtras ActualEdgeSnapshot.
From NutFixed Require CSRPortEventOrigin CSRPortEventCapture CSRPortEventBanks.
From NutFixed Require Import CSRPortData CSRPortEventPacket CSRPortEventPacked CSRPortEventTrace
 CSRPortIllegal CSRPortLocal CSRPortALU CSRPortIdleControl CSRPortIdleWiring CSRPortSystemActive
 EventPortVector EventPortSources CSRPortTrapPulse CSRPortModeTime RFPortRun.
From NutFixed Require Import CSRPortAsyncBits CSRPortEventRequests MemoryExceptionRunScope RFPortJointWindow.
From NutFixed Require Import RFPortJointEventVisible EventPortCommit MemoryEventActual.
From NutFixed Require Import MemoryPayloadCauses MemoryPayloadModeMask MemoryPayloadPermission.
From NutFixed Require Import MemoryPayloadCausesISA.
Module EventReplayValid.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Local Notation commit:=EventValidOrigins.committed.
Local Notation ex:=MemoryPayloadCausesISA.conflict.
Local Notation delivered:=MemoryEventActual.MemoryEventActual.delivered.
Definition discrepancy stores s:Prop:=
 (commit s=true /\ ~ex stores) \/ (commit s=false /\ ex stores).
Lemma compare (a b:bool) (p:Prop): (a=false <-> ~p) ->
 (a=b <-> ~((b=true /\ ~p) \/ (b=false /\ p))).
Proof.
 move=> Eq. split.
 - move=> AB. subst a. move=> [[B H]|[B P]].
   + have Q:=proj2 Eq H. by rewrite B in Q.
   exact (proj1 Eq B P).
 move=> No. case B:b.
 - case A:a;first reflexivity. exfalso. exact (No (or_introl (conj B (proj1 Eq A)))).
 apply (proj2 Eq). move=> P. exact (No (or_intror (conj B P))).
Qed.
Lemma delivery choices init start xs states stores:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs states stores ->
 (delivered stores=false <-> ~ex stores).
Proof.
 move=> Init Log.
 have E:=MemoryPayloadCauses.exact_overlap _ _ _ _ _ _ Init Log.
 have H:=MemoryPayloadCausesISA.same _ _ _ _ _ Log.
 refine (iff_trans (iff_sym (Bool.negb_true_iff _)) _).
 refine (iff_trans (MemoryExceptionRunScope.timing stores) _).
 refine (iff_trans E _). split.
 - move=> Q P. exact (Q (proj2 H P)).
 move=> Q P. exact (Q (proj1 H P)).
Qed.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Local Notation tick:=(R.observation_phase inputs).
Local Notation final:=(C.final_state result).
Definition failure:=exists st stores,C.state_at [::] final=Some st /\
 RFObservation.actual_log choices inputs result stores /\ enabled event_valid choices tick st /\
 discrepancy stores (C.current_values st).
Theorem iff10:lo_assert_backend_wbu_checker_checker_assert_77_10 choices tick final <-> ~failure.
Proof.
 have [state [te Snap]]:=S.observed _ _ _ Run.
 rewrite (EventValidRoute.run_iff _ _ _ Run). split.
 - move=> H [st [stores [Root [[initial [Init Log]] [On Diff]]]]].
   rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst st.
   have A:=H _ _ _ Init Log (S.root Snap) On. rewrite (EventValidOrigins.commit_source Snap) in A.
   exact (proj1 (compare _ _ _ (delivery _ _ _ _ _ _ Init Log)) A Diff).
 move=> No initial stores st Init Log Root On.
 rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst st.
 rewrite (EventValidOrigins.commit_source Snap).
 apply (proj2 (compare _ _ _ (delivery _ _ _ _ _ _ Init Log))).
 move=> Diff. apply No. exists state,stores.
 exact (conj (S.root Snap) (conj (ex_intro _ initial (conj Init Log)) (conj On Diff))).
Qed.
End Run.
Print Assumptions iff10.
End EventReplayValid.
