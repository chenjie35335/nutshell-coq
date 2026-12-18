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
Module EventReplayPriorQuiet.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData
 CSRPortModeTime.CSRPortModeTime CSRPortEventPacked.CSRPortEventPacked
 CSRPortEventTrace.CSRPortEventTrace EventPortVector.EventPortVector EventPortSources.EventPortSources.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Local Notation signals:=CSRPortEventRequests.CSRPortEventRequests.signals.
Local Notation checked:=CSRPortEventRequests.CSRPortEventRequests.checked.
Definition control x y d:=
 (active y 11610%num=true ->EventReplayDemand.selected (signals x d) (physical y)) /\
 (active x 75994%num=true ->silent d /\
    (active y 11610%num=false ->raised (signals x d)=false)) /\
 (active y 19315%num=false ->checked x y d).
Lemma blank m:raised m=false ->vector m=zeros 16.
Proof.
 move=> Empty.
 have Off:forall b,List.In b (vector m) -> b=false.
 { move=> [|] I;last reflexivity.
   have H:=CSRPortEventRequests.CSRPortEventRequests.member_raises _ I.
   rewrite /raised H in Empty. discriminate. }
 unfold vector.
 rewrite (Off (b0 m) ltac:(by left)).
 rewrite (Off (b1 m) ltac:(do 1 right;by left)).
 rewrite (Off (b2 m) ltac:(do 2 right;by left)).
 rewrite (Off (b3 m) ltac:(do 3 right;by left)).
 rewrite (Off (b4 m) ltac:(do 4 right;by left)).
 rewrite (Off (b5 m) ltac:(do 5 right;by left)).
 rewrite (Off (b6 m) ltac:(do 6 right;by left)).
 rewrite (Off (b7 m) ltac:(do 7 right;by left)).
 rewrite (Off (b8 m) ltac:(do 8 right;by left)).
 rewrite (Off (b9 m) ltac:(do 9 right;by left)).
 rewrite (Off (b10 m) ltac:(do 10 right;by left)).
 rewrite (Off (b11 m) ltac:(do 11 right;by left)).
 rewrite (Off (b12 m) ltac:(do 12 right;by left)).
 rewrite (Off (b13 m) ltac:(do 13 right;by left)).
 rewrite (Off (b14 m) ltac:(do 14 right;by left)).
 rewrite (Off (b15 m) ltac:(do 15 right;by left)).
 reflexivity.
Qed.
Lemma quiet {choices phase states state te} (snap:S.snapshot choices phase states state te) x d:
 let y:=C.current_values state in
 (active y 11610%num=true ->EventReplayDemand.selected (signals x d) (physical y)) ->
 (active x 75994%num=true ->silent d /\
    (active y 11610%num=false ->raised (signals x d)=false)) ->
 active y 19315%num=false ->checked x y d.
Proof.
 move=> y Compare Async Off. split;last exact Async.
 move=> Live. have No:raised (physical y)=false:=
   Logic.eq_trans (Logic.eq_sym (reference_decision snap)) Off.
 have Out:=Logic.eq_trans (proj1 (Compare Live)) No.
 have Eq:=EventReplayDemand.unique _ _ (Logic.eq_trans (blank _ Out) (Logic.eq_sym (blank _ No))).
 refine (conj (Logic.eq_sym (f_equal b0 Eq)) (conj (f_equal b1 Eq)
   (conj (fun _=>f_equal b2 Eq) (conj (f_equal b3 Eq)
   (conj (f_equal b4 Eq) (conj (f_equal b6 Eq)
   (conj (fun _=>f_equal b8 Eq) (conj (fun _=>f_equal b9 Eq)
   (conj (fun _=>f_equal b11 Eq) (conj (f_equal b12 Eq)
   (conj (f_equal b13 Eq) (f_equal b15 Eq)))))))))))).
Qed.
Theorem derive choices start xs older past {phase states state te}
 (snap:S.snapshot choices phase states state te) x:
 let y:=C.current_values state in
 RFObservation.logged choices start xs older past ->
 EventReplayDemand.compact x y past ->control x y (origin past).
Proof.
 move=> y Log [Select Async]. split;first exact Select.
 have Gate:active x 75994%num=true -> silent (origin past) /\
    (active y 11610%num=false ->raised (signals x (origin past))=false).
 { move=> On. have [B Stalled]:=Async On.
   exact (conj (proj2 (EventReplayDemand.silence _ _ _ _ _ Log) B) Stalled). }
 exact (conj Gate (quiet snap _ _ Select Gate)).
Qed.
Print Assumptions derive.
End EventReplayPriorQuiet.
