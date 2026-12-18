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
From NutFixed Require Import MemoryPayloadCausesISA EventReplayCauseInput.
From NutFixed Require Import EventReplayIssue.
From NutFixed Require Import EventReplayDemand.
From NutFixed Require Import RFPortStorage CSRPortReturnActive CSRPortCandidate CSRPortUnitRetire
 RFPortJointNoAGates RFPortJointWBResolution RFPortJointTrapDrop EventReplayHeads.
Module EventReplayPriorDrop.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData
 EventPortVector.EventPortVector EventPortSources.EventPortSources.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Local Notation signals:=CSRPortEventRequests.CSRPortEventRequests.signals.
Lemma first a b:cause a=cause b -> b3 a=b3 b.
Proof.
 move=> Eq. have E:=f_equal EventReplayHeads.leading Eq.
 rewrite !EventReplayHeads.above in E.
 exact (f_equal (fun t:bool*bool*bool=>t.1.1) E).
Qed.
Lemma top a:b3 a=true -> raised a=true.
Proof.
 move=> H. apply (CSRPortEventRequests.CSRPortEventRequests.member_raises (vector a)).
 do 3 right. by left.
Qed.
Lemma unit {choices phase states state te} (snap:S.snapshot choices phase states state te) d:
 let x:=C.current_values state in
 b3 (signals x d)=true ->Store.acc 8367%num x=from_nat 3 3.
Proof.
 move=> x On.
 change (CSRPortSystemActive.CSRPortSystemActive.breakpoint x=true) in On.
 rewrite /CSRPortSystemActive.CSRPortSystemActive.breakpoint
  /CSRPortReturnActive.CSRPortReturnActive.selects /CSRPortReturnActive.CSRPortReturnActive.ready in On.
 have /andP[/andP[/andP[Valid _] _] _]:=On.
 have A:=negbTE Valid.
 rewrite (proj1 (CSRPortUnitRetire.CSRPortUnitRetire.front snap)) in A.
 exact (proj1 (CSRPortCandidate.CSRPortCandidate.ready _ _ _ (RFJointNoAGates.w8367 snap)
  (RFJointNoAGates.w8409 snap) (RFJointNoAGates.w8351 snap) A)).
Qed.
Theorem suppressed {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2) past d:
 let x:=lane_store v in let y:=lane_store u in
 CSRPortTrapPulse.CSRPortTrapPulse.alignment x y ->
 active y 11610%num=true ->
 cause (signals x d)=cause (physical y) ->
 b3 (physical y)=true ->
 active y 19315%num=true /\ Store.acc 8367%num x=from_nat 3 3 /\
 RFJointWBResolution.dropped x past.
Proof.
 move=> x y Al Live Eq Break.
 have Unit:=unit (RFStorage.snapshot v) d (Logic.eq_trans (first _ _ Eq) Break).
 have Trap:active y 19315%num=true:=Logic.eq_trans (reference_decision (RFStorage.snapshot u)) (top _ Break).
 have EX:=proj2 (EventPortCommit.EventPortCommit.commit_capture v w u (negbTE Live)).
 exact (conj Trap (conj Unit (RFJointTrapDrop.control v w u past Al EX (negbTE Live) Trap Unit))).
Qed.
Print Assumptions suppressed.
End EventReplayPriorDrop.
