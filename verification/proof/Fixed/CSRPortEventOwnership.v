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
Module CSRPortEventOwnership.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData
 CSRPortModeTime.CSRPortModeTime CSRPortDecode.CSRPortDecode CSRPortOpcode.CSRPortOpcode
 CSRPortTransaction.CSRPortTransaction CSRPortEventQueueRead.CSRPortEventQueueRead
 CSRPortEventPacket.CSRPortEventPacket CSRPortEventPacked.CSRPortEventPacked
 CSRPortEventTrace.CSRPortEventTrace.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma normal choices init start xs states x past op :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs states (x::past) ->
 opcode (instruction (Store.acc 76035%num x))=literal32 op ->
 Store.acc 8366%num x<>zeros 7 -> value Flag15 (origin past)=false.
Proof.
 move=> Init Log Code NZ.
 have [stalls [issue [tail [f [pkt [p [_ [_ [Issued [Push [Pos [Pattern Valid]]]]]]]]]]]]:=
 CSRPortLoggedPacket.CSRPortLoggedPacket.ownership _ _ _ _ _ _ _ _ Init Log Code NZ.
 have [ph [st [te [ss [Snap Same]]]]]:=RFCSRInstruction.logged_snap choices start _ _
    (or_intror (RFCSRInstruction.issued _ _ _ _ Push):List.In pkt (x::past)) _ _ Log.
 rewrite /origin Issued (positioned _ _ Pos) Push. subst pkt.
 exact (CSRPortFunctionPage.CSRPortFunctionPage.page_clear Snap p op Pattern Valid).
Qed.
Definition active_form (_:C.circuit_state) (_:seq C.sample) (_ _ _:C.circuit_state) x y:=
 (forall f,active y 11610%num=true -> Store.acc 8366%num x<>zeros 7 ->
 opcode (instruction (Store.acc 76035%num x))=literal32 f -> is_zero (Store.acc 75730%num y)=false) /\
 (forall f,fetched f y -> Store.acc 8366%num x=from_nat 7 (f3 f)).
Theorem derive choices inputs:
 windows choices inputs (CSRPortEventRequests.CSRPortEventRequests.conditions choices) ->
 windows choices inputs active_form.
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
   have [_ [_ [_ [_ [_ [_ [_ [_ [_ [Page _]]]]]]]]]]:=Flags Live.
   have Off:=normal _ _ _ _ _ _ _ _ Init A Code NZ.
   have Ref:active (lane_store u) 65828%num=false by rewrite -Page.
   have H:=CSRPortFetchPage.CSRPortFetchPage.actual SU.
   change (active (lane_store u) 65828%num=(active (lane_store u) 11610%num && ~~active (lane_store u) 75730%num)) in H.
   rewrite Ref Live andTb /active negbK in H. exact (Logic.eq_sym H).
 move=> f Fetch.
 have [Live Code]:=Fetch.
 have [Eq _]:=align v w u f (CSRPortOwnedOperation.CSRPortOwnedOperation.operands u WB) Fetch.
 have NotNop:Store.acc 19145%num (lane_store u)<>from_nat 32 19.
 { move=> Nop. rewrite Nop in Code. destruct f;vm_compute in Code;discriminate. }
 have Ok:=CSRPortFetchPage.CSRPortFetchPage.ordinary SU Live NotNop.
 have [_ [Access [_ [_ [_ [_ [_ [_ [_ [Page _]]]]]]]]]]:=Flags Live.
 have [_ On]:=EventPortCommit.EventPortCommit.commit_capture v w u (negbTE Live).
 have Valid:active (lane_store v) 75994%num=true by rewrite /active On.
 have [Quiet _]:=Async Valid.
 have Clear:CSRPortEventClear.CSRPortEventClear.pass (origin past).
 { move:Quiet Access Page. case:(origin past)=>[[pkt p]|];last by [].
   move=> Quiet Access Page. split;first by rewrite Quiet.
   exact (conj Access (Logic.eq_trans Page Ok)). }
 rewrite Eq in Code. exact (CSRPortEventFunction.CSRPortEventFunction.function_code _ _ _ _ _ _ _ _ Init A Code Clear).
Qed.
Print Assumptions derive.
End CSRPortEventOwnership.
