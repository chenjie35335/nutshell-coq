From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoEvalInputs LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutProof Require Import DecoderMaskProjection LoExpressionFacts.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerRowsExact CheckerSnapshot CheckerWiring CheckerRoutes RFPortRun RFPortObservation RFPortJointMode RFPortJointWindow RFPortJointBits EventPortSources EventPortVector EventPortSignals MemoryEventActual CSRPortTrapPulse CSRPortPendingInputs CSRPortIFUIntrTypes CSRPortAsyncBits CSRPortEventPacked CSRPortEventPacket CSRPortEventTrace CSRPortEventBanks CSRPortEventIRQSlices CSRPortEventQueuePaths CSRPortEventQueueRead CSRPortDecoderFault CSRPortData ForwardNodes ActualEdgeSnapshot MemoryDataRequest CSRPortResetWarm RFPortJointActive EventPortCommit.
From NutFixed Require Import RFPortJointEventVisible EventPortGuard MemoryAssertion.
From NutFixed Require Import MemoryPayloadRetire CSRPortThreeView EventPortRegisters EventPortDelay
 ReferenceEventValid ReferenceEventPayload PCPortRegisters PCPortReference CommitPCContract
 EventReplayPacket EventReplayWindow EventReplayIdle.
From NutFixed Require Import EventReplayPayload.
Module EventReplayInstruction.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples EventReplayWindow ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp S.table S.base R.eval_module.
Local Notation event:=EventValidOrigins.committed.
Definition difference6:difference:=fun y _ x past=>
 let a:=fit (EventReplayPacket.inst x past) in
 if event y then if is_zero (Store.acc 75730%num y) then a!=from_nat 64 19
 else high 32 a!=zeros 32 else a!=zeros 64.
Lemma upper a:size a = 64 ->
 (a!=fit (zext 32 (CSRPortThreeView.CSRPortThreeView.payload a)))=(high 32 a!=zeros 32).
Proof.
 move=> Width.
 have Split:a=low 32 a++high 32 a by symmetry;apply cat_low_high;exact (esym Width).
 rewrite /fit /CSRPortThreeView.CSRPortThreeView.payload -(@low_as_extract 32 _ (Logic.eq_refl true))
  !fit_uint_low (low_low _ (leqnn 32)).
 have Len:=low_size (zext 32 (low 32 a)). rewrite size_zext size_low in Len.
 rewrite Len. apply (congr1 negb). apply/idP/idP.
 - move/eqP=> E. apply/eqP. by rewrite {1}E /zext (@high_size_cat _ _ _ (size_zeros _)).
 move/eqP=> E. apply/eqP. by rewrite {1}Split E.
Qed.
Lemma same y w x past:EventReplayPayload.instruction y w x past=difference6 y w x past.
Proof.
 rewrite /EventReplayPayload.instruction /EventReplayPayload.word /difference6.
 case:(event y);last reflexivity. case:(is_zero (Store.acc 75730%num y));first reflexivity.
 apply upper. by rewrite /fit fit_uint_low size_low.
Qed.
Theorem iff6 choices inputs result:generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_81_6 choices (R.observation_phase inputs) (C.final_state result) <->
 ~failure choices inputs result Instruction difference6).
Proof.
 move=> Run. rewrite (EventReplayPayload.iff6 _ _ _ Run).
 have E:forall stores,mismatch EventReplayPayload.instruction stores=mismatch difference6 stores.
 { move=> [|y [|w [|x past]]];try reflexivity. exact (same _ _ _ _). }
 split.
 - move=> No [st [stores [Root [Log [On Hit]]]]]. apply No. exists st,stores.
   rewrite E. exact (conj Root (conj Log (conj On Hit))).
 move=> No [st [stores [Root [Log [On Hit]]]]]. apply No. exists st,stores.
 rewrite E in Hit. exact (conj Root (conj Log (conj On Hit))).
Qed.
Print Assumptions iff6.
End EventReplayInstruction.
