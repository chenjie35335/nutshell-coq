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
Module EventReplayIssue.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortData.CSRPortData CSRPortIdleWiring.CSRPortIdleWiring EventPortVector.EventPortVector
 CSRPortEventTrace.CSRPortEventTrace.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Local Notation requests:=CSRPortEventRequests.CSRPortEventRequests.signals.
Local Notation line:=CSRPortEventRequests.CSRPortEventRequests.line.
Definition accepted x:=active x 8409%num && ~~active x 8351%num.
Definition access x:=if active x 80126%num then active x 76070%num && active x 80366%num else active x 80243%num.
Definition misread x:=access x && active x 80516%num && active x 80514%num && active x 80511%num.
Definition miswrite x:=access x && active x 80508%num && active x 80505%num.
Definition synchronous x past:=let m:=requests x (origin past) in
 Mask false (b1 m) (b2 m) (b3 m) (misread x) false (miswrite x) false
 (b8 m) (b9 m) false (b11 m) (b12 m) (b13 m) false (b15 m).
Definition conflict stores:Prop:=match stores with
 |_::w::x::past=>is_zero (Store.acc 76042%num w) && is_zero (Store.acc 76042%num x) && accepted x=true /\
 (raised (synchronous x past)=true \/ ~ MemoryPayloadCausesISA.blocked (origin past))
 |_=>False end.
Definition number x past:=let m:=synchronous x past in if accepted x && raised m then cause m else 0.
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma issued:lsb (Store.acc 75993%num s)=accepted s.
Proof.
 rewrite (b75993 snap) (n75993 snap) (n76497 snap). reflexivity.
Qed.
Lemma live:active s 80174%num=access s.
Proof. rewrite (n80174 snap) (n80173 snap) (n80244 snap) (n76071 snap). reflexivity. Qed.
Lemma load:line s 80463%num=misread s.
Proof.
 rewrite /line (b80463 snap) (n80463 snap) (n80512 snap) (n80515 snap) live.
 change (~~is_zero (C.fit (Fuint 1) [::misread s])=misread s). by case:(misread s).
Qed.
Lemma store:line s 80462%num=miswrite s.
Proof.
 rewrite /line (b80462 snap) (n80462 snap) (n80506 snap) live.
 change (~~is_zero (C.fit (Fuint 1) [::miswrite s])=miswrite s). by case:(miswrite s).
Qed.
Lemma actual past:requests s (origin past)=synchronous s past.
Proof. rewrite {1}/requests load store. reflexivity. Qed.
Lemma encoded past:EventReplayCauseInput.code s (requests s (origin past))=number s past.
Proof. rewrite /EventReplayCauseInput.code issued actual. reflexivity. Qed.
End Current.
Theorem same choices initial xs states stores:RFObservation.logged choices initial xs states stores ->
 (MemoryPayloadCausesISA.conflict stores <->conflict stores).
Proof.
 move=> Log. destruct stores as [|y [|w [|x past]]];try exact (iff_refl _).
 have [_p [_s [_k [_uv [Tail _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [_q [_t [_j [_wv [Mid _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 have [p [pre [i [u [Old [V _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Mid.
 subst x. have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
 cbn [MemoryPayloadCausesISA.conflict conflict].
 rewrite /EventValidOrigins.permits /lane_store (issued Snap) (actual Snap).
 exact (iff_refl _).
Qed.
Print Assumptions same.
Print Assumptions encoded.
End EventReplayIssue.
