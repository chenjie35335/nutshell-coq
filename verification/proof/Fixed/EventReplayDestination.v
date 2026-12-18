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
From NutFixed Require Import CSRPortTrapXL CSRPortTrapDestination CSRPortMisaStep
 CSRPortMisaHistory CSRPortModeHistory CSRPortIRQPorts EventPortReferenceVector.
Module EventReplayDestination.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 EventPortSources.EventPortSources EventPortVector.EventPortVector.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma execution choices initial xs states stores :
 RFObservation.logged choices initial xs states stores -> ProtocolRun.execute choices initial xs states.
Proof.
 move=> Log. induction Log as [|p prev tail sample states st Log IH Eval Root];first reflexivity.
 unfold ProtocolRun.execute in IH |- *.
 rewrite -cats1 R.execute_samples_append add0n IH. exact (f_equal (fun outcome:option C.circuit_state => match outcome with Some s => Some s | None => None end) Eval).
Qed.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Local Notation tick:=(R.observation_phase inputs).
Local Notation final:=(C.final_state result).
Theorem routed state:C.state_at [::] final=Some state ->
 EventValidOrigins.committed (C.current_values state)=true ->destination (C.current_values state).
Proof.
 move=> Root On. have [st [te Snap]]:=S.observed _ _ _ Run.
 rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst state.
 rewrite -(EventValidOrigins.commit_source Snap) in On.
 have [_st [stores [_ [[initial [Init Log]] _]]]]:=RFObservation.generated_observation _ _ _ Run.
 case Small:(size stores<3).
 { have Off:=EventValidRoute.cold choices inputs result initial stores st te Init Log Snap Small.
   by rewrite Off in On. }
 destruct stores as [|y [|z [|x past]]];try discriminate Small.
 have [p2 [s1 [k [uv [Tail [U [Full WB]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [p1 [s0 [j [wv [LogX [W [S1 Mid]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 have [pre [prev [i [v [Old [X [S0 EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ LogX.
 subst p2 p1.
 have Split:samples inputs=cat pre [::i;j;k] by rewrite Full -!cats1 -!catA.
 have [_ [_ High]]:=CSRPortModeTime.CSRPortModeTime.timing _ _ _ _ _ _ Run Split.
 have Trace:=execution _ _ _ _ _ Old.
 have E0:=CSRPortModeHistory.CSRPortModeHistory.extend _ _ _ _ _ _ Trace EX.
 have First:CSRPortMisaStep.CSRPortMisaStep.saved CSRPortIRQPorts.CSRPortIRQPorts.misa_reset s0.
 { move:E0 High. generalize pre. move=> [|first oldtail] E0 High.
   - exact (CSRPortMisaHistory.CSRPortMisaHistory.prefix _ _ _ i [::] _ Init High E0).
   exact (CSRPortMisaHistory.CSRPortMisaHistory.prefix _ _ _ first (rcons oldtail i) _ Init High E0). }
 have [Saved1 _]:=CSRPortMisaHistory.CSRPortMisaHistory.keep _ _ _ _ _ First Mid.
 have Hist:=proj2 (CSRPortMisaHistory.CSRPortMisaHistory.keep _ _ _ _ _ Saved1 WB) _ (S.root Snap).
 have Mode:CSRPortTrapXL.CSRPortTrapXL.rv64 (C.current_values st) by rewrite /CSRPortTrapXL.CSRPortTrapXL.rv64 Hist.
 have /andP[Live Fault]:=On.
 exact (CSRPortTrapDestination.CSRPortTrapDestination.actual Snap Mode Live Fault).
Qed.
End Run.
Print Assumptions routed.
End EventReplayDestination.
