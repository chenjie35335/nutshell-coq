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
 CSRPortEventRequests CSRPortEventClear CSRPortEventFunction CSRPortFunctionPage CSRPortFetchPage
 CSRPortLoggedPacket CSRPortModeTime CSRPortTransaction CSRPortOpcode CSRPortOwnedOperation
 RFPortRun EventPortCommit.
From NutFixed Require Import CSRPortCommandAlignment CSRPortCommandFilter CSRPortCommandCommit CSRPortCompactBreak
 CSRPortCommandEX CSRPortCommitReady CSRPortXRetDUT CSRPortCommandTable.
From NutFixed Require Import CSRPortEventOwnership CSRPortCommandWindow EventPortVector EventPortSources
 EventReplayDemand EventReplayHeads EventReplayProgram.
Module EventReplayClients.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData
 CSRPortModeTime.CSRPortModeTime CSRPortDecode.CSRPortDecode CSRPortOpcode.CSRPortOpcode
 CSRPortTransaction.CSRPortTransaction CSRPortEventQueueRead.CSRPortEventQueueRead
 CSRPortEventPacket.CSRPortEventPacket CSRPortEventPacked.CSRPortEventPacked
 CSRPortEventTrace.CSRPortEventTrace.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.

Local Notation physical:=EventPortSources.EventPortSources.physical.
Local Notation signals:=CSRPortEventRequests.CSRPortEventRequests.signals.
Local Notation normal:=CSRPortEventOwnership.CSRPortEventOwnership.normal.
Lemma pass d:silent d ->value Flag26 d=false -> value Flag15 d=false ->
 CSRPortEventClear.CSRPortEventClear.pass d.
Proof.
 case:d=>[[pkt p]|];last by [].
 move=> Quiet Access Page. split;first by rewrite Quiet. exact (conj Access Page).
Qed.
Theorem ownership choices inputs:
 windows choices inputs (EventReplayDemand.conditions choices) ->
 windows choices inputs CSRPortEventOwnership.CSRPortEventOwnership.active_form.
Proof.
 move=> Raw start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Run EX Mid WB.
 have Need:=Raw _ _ _ _ _ _ _ _ _ _ v w u Init Split Run EX Mid WB.
 unfold ProtocolRun.initial_run in Init.
 have [st [_ [_ History]]]:=RFTrace.replay _ _ _ _ _ Init Run.
 have [past [Log _]]:=RFObservation.from_history _ _ _ _ _ History.
 have A:=RFObservation.append _ _ _ _ _ _ _ _ Log EX (view_root v).
 have B:=RFObservation.append _ _ _ _ _ i1 s1 _ A ltac:(by rewrite size_rcons) (view_root w).
 have D:=RFObservation.append _ _ _ _ _ i2 s2 _ B ltac:(by rewrite !size_rcons) (view_root u).
 have [Flags Async]:=Need (lane_store w) past D.
 have SU:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
 split.
 - move=> f Live NZ Code.
   have Off:=normal _ _ _ _ _ _ _ _ Init A Code NZ.
   have Cause:=proj2 (Flags Live).
   case N:(Store.acc 19145%num (lane_store u)==from_nat 32 19);last first.
   { exact (CSRPortFetchPage.CSRPortFetchPage.fetch SU (negbTE Live) (elimF eqP N)). }
   have NoBreak:=EventReplayHeads.observed SU Live.
   rewrite (eqP N) EventReplayHeads.nop in NoBreak.
   have P:=proj1 (EventReplayHeads.page _ _ Cause NoBreak).
   change (value Flag15 (origin past)=active (lane_store u) 65828%num) in P.
   have Ref:active (lane_store u) 65828%num=false by rewrite -P.
   have H:=CSRPortFetchPage.CSRPortFetchPage.actual SU.
   change (active (lane_store u) 65828%num=(active (lane_store u) 11610%num && ~~active (lane_store u) 75730%num)) in H.
   rewrite Ref Live andTb /active negbK in H. exact (Logic.eq_sym H).
 move=> f Fetch.
 have [Live Code]:=Fetch.
 have [Eq _]:=align v w u f (CSRPortOwnedOperation.CSRPortOwnedOperation.operands u WB) Fetch.
 have NotNop:Store.acc 19145%num (lane_store u)<>from_nat 32 19.
 { move=> Nop. rewrite Nop in Code. destruct f;vm_compute in Code;discriminate. }
 have Ok:=CSRPortFetchPage.CSRPortFetchPage.ordinary SU Live NotNop.
 have NoBreak:=EventReplayHeads.observed SU Live.
 rewrite (EventReplayHeads.csr _ _ _ Code) in NoBreak.
 have [Page Access]:=EventReplayHeads.page _ _ (proj2 (Flags Live)) NoBreak.
 have Good:value Flag26 (origin past)=false:=Access Ok.
 have NoPage:value Flag15 (origin past)=false:=Logic.eq_trans Page Ok.
 have [_ On]:=EventPortCommit.EventPortCommit.commit_capture v w u (negbTE Live).
 have Valid:active (lane_store v) 75994%num=true by rewrite /active On.
 have [Quiet _]:=Async Valid.
 have Clear:=pass _ (proj2 (EventReplayDemand.silence _ _ _ _ _ Log) Quiet) Good NoPage.
 rewrite Eq in Code. exact (CSRPortEventFunction.CSRPortEventFunction.function_code _ _ _ _ _ _ _ _ Init A Code Clear).
Qed.
Theorem command choices inputs:
 windows choices inputs (EventReplayDemand.conditions choices) ->
 windows choices inputs CSRPortCommandWindow.CSRPortCommandWindow.instruction.
Proof.
 move=> Raw start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Run EX Mid WB.
 have Need:=Raw _ _ _ _ _ _ _ _ _ _ v w u Init Split Run EX Mid WB.
 unfold ProtocolRun.initial_run in Init.
 have [st [_ [_ History]]]:=RFTrace.replay _ _ _ _ _ Init Run.
 have [past [Log _]]:=RFObservation.from_history _ _ _ _ _ History.
 have A:=RFObservation.append _ _ _ _ _ _ _ _ Log EX (view_root v).
 have B:=RFObservation.append _ _ _ _ _ i1 s1 _ A ltac:(by rewrite size_rcons) (view_root w).
 have D:=RFObservation.append _ _ _ _ _ i2 s2 _ B ltac:(by rewrite !size_rcons) (view_root u).
 have [Flags Async]:=Need (lane_store w) past D.
 have SU:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
 move=> Live Low.
 have [NoBreak [NoPage NoIllegal]]:=CSRPortCommandCommit.CSRPortCommandCommit.quiet SU Low.
 have No:EventPortVector.EventPortVector.raised (physical (lane_store u))=false.
 { rewrite -(EventPortSources.EventPortSources.reference_decision SU). exact Low. }
 have All:=Logic.eq_trans (proj1 (Flags Live)) No.
 have [Access [Ill Page]]:=EventReplayHeads.clear _ All.
 have Err:(CSRPortEventRequests.CSRPortEventRequests.illegal (lane_store v) || value Flag25 (origin past))=false:=Ill.
 have Legal:=proj2 (proj1 (Bool.orb_false_iff _ _) Err).
 have [_ On]:=EventPortCommit.EventPortCommit.commit_capture v w u (negbTE Live).
 have Valid:active (lane_store v) 75994%num=true by rewrite /active On.
 have [Quiet _]:=Async Valid.
 have Clear:=pass _ (proj2 (EventReplayDemand.silence _ _ _ _ _ Log) Quiet) Access Page.
 have [M S0]:=CSRPortCommandCommit.CSRPortCommandCommit.tags SU Live NoIllegal.
 have Eq:=CSRPortCommandCommit.CSRPortCommandCommit.actual v w u Live NoPage.
 have Same:NBitsDef.low 32 (Store.acc 19145%num (lane_store u))=
   CSRPortOpcode.CSRPortOpcode.instruction (Store.acc 76035%num (lane_store v)).
 { rewrite Eq /CSRPortOpcode.CSRPortOpcode.instruction ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. exact (low_low _ (leqnn 32)). }
 rewrite Same in M. rewrite Same in S0.
 apply (CSRPortCommandAlignment.CSRPortCommandAlignment.align _ _ _ M S0).
 - move=> c Full Code.
   have [Enable Flush]:=CSRPortCommitReady.CSRPortCommitReady.transfer v w u Live.
   have Actual:=CSRPortCommandEX.CSRPortCommandEX.function_code _ _ _ _ _ _ _ c Init A Full Code Clear Enable Flush.
   have [Ready _]:=CSRPortXRetDUT.CSRPortXRetDUT.run (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v) _ Actual.
   exact (conj Ready (proj2 (proj2 Actual))).
 move=> Ready.
 have [One|Compact]:=CSRPortCommandFilter.CSRPortCommandFilter.candidates _ _ _ _ _ _ _ Init A Ready Clear Legal.
 - exact One.
 have Ref:NBitsDef.low 16 (Store.acc 19145%num (lane_store u))=CSRPortCompactBreak.CSRPortCompactBreak.code.
 { rewrite Eq. exact Compact. }
 have Raised:=CSRPortCompactBreak.CSRPortCompactBreak.active_break SU Live Ref.
 by rewrite NoBreak in Raised.
Qed.
Definition uses (_:F.invalid_choices) a p s t u x y:=
 CSRPortEventRequests.CSRPortEventRequests.aligned a p s t u x y /\
 CSRPortEventOwnership.CSRPortEventOwnership.active_form a p s t u x y /\
 CSRPortCommandWindow.CSRPortCommandWindow.instruction a p s t u x y.
Theorem combined choices inputs:windows choices inputs (EventReplayDemand.conditions choices) ->
 windows choices inputs (uses choices).
Proof.
 move=> Raw start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Run EX Mid WB.
 have A:=EventReplayDemand.aligned _ _ Raw _ _ _ _ _ _ _ _ _ _ v w u Init Split Run EX Mid WB.
 have B:=ownership _ _ Raw _ _ _ _ _ _ _ _ _ _ v w u Init Split Run EX Mid WB.
 have D:=command _ _ Raw _ _ _ _ _ _ _ _ _ _ v w u Init Split Run EX Mid WB.
 exact (conj A (conj B D)).
Qed.
Print Assumptions combined.
End EventReplayClients.
