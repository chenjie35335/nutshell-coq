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
Module CSRPortCommandWindow.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData
 CSRPortModeTime.CSRPortModeTime CSRPortDecode.CSRPortDecode CSRPortOpcode.CSRPortOpcode
 CSRPortTransaction.CSRPortTransaction CSRPortEventQueueRead.CSRPortEventQueueRead
 CSRPortEventPacket.CSRPortEventPacket
 CSRPortEventTrace.CSRPortEventTrace.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition instruction (_:C.circuit_state) (_:seq C.sample) (_ _ _:C.circuit_state) x y:=
 active y 11610%num=true -> active y 19315%num=false ->
 CSRPortCommandAlignment.CSRPortCommandAlignment.instruction x y.
Theorem derive choices inputs:
 windows choices inputs (CSRPortEventRequests.CSRPortEventRequests.conditions choices) ->
 windows choices inputs instruction.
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
 have [_ [Access [Ill [_ [_ [_ [_ [_ [_ [Page _]]]]]]]]]]:=Flags Live.
 have Err:=Ill (conj NoBreak NoPage).
 rewrite NoIllegal in Err.
 have Legal:=proj2 (proj1 (Bool.orb_false_iff _ _) Err).
 have [_ On]:=EventPortCommit.EventPortCommit.commit_capture v w u (negbTE Live).
 have Valid:active (lane_store v) 75994%num=true by rewrite /active On.
 have [Quiet _]:=Async Valid.
 have Clear:CSRPortEventClear.CSRPortEventClear.pass (origin past).
 { move:Quiet Access Page. case:(origin past)=>[[pkt p]|];last by [].
   move=> Quiet Access Page. split;first by rewrite Quiet.
   exact (conj Access (Logic.eq_trans Page NoPage)). }
 have [M S0]:=CSRPortCommandCommit.CSRPortCommandCommit.tags SU Live NoIllegal.
 have Eq:=CSRPortCommandCommit.CSRPortCommandCommit.actual v w u Live NoPage.
 have Same:low 32 (Store.acc 19145%num (lane_store u))=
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
 have Ref:low 16 (Store.acc 19145%num (lane_store u))=CSRPortCompactBreak.CSRPortCompactBreak.code.
 { rewrite Eq. exact Compact. }
 have Raised:=CSRPortCompactBreak.CSRPortCompactBreak.active_break SU Live Ref.
 by rewrite NoBreak in Raised.
Qed.
Print Assumptions derive.
End CSRPortCommandWindow.
