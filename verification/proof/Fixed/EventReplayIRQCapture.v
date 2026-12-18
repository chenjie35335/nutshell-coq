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
From NutFixed Require Import RFPortStorage CSRPortCandidate CSRPortUnitRetire CSRPortIdleTypes
 CSRPortTrapLogic EventInterruptCone.
Module EventReplayIRQCapture.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData
 CSRPortIdleWiring.CSRPortIdleWiring CSRPortIdleTypes.CSRPortIdleTypes
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Local Notation irq:=CSRPortTrapPulse.CSRPortTrapPulse.irq.
Local Notation zero:=EventInterruptCone.EventInterruptCone.priority_zero.
Local Notation safe:=EventInterruptCone.EventInterruptCone.safe_capture.
Definition even_off x:=active x 76011%num=false /\ active x 76009%num=false /\
 active x 76007%num=false /\ active x 76005%num=false /\
 active x 76003%num=false /\ active x 76001%num=false.
Lemma gates:map (nth (@Sskip VarOrder.T) lo_module_0_stmts) [::21569;21570]=
 [::lo_module_0_stmt_21569;lo_module_0_stmt_21570].
Proof. vm_compute;reflexivity. Qed.
Lemma gate_bound:all (fun n=>n<size lo_module_0_stmts) [::21569;21570].
Proof. vm_compute;reflexivity. Qed.
Lemma member st:List.In st [::lo_module_0_stmt_21569;lo_module_0_stmt_21570] ->List.In st lo_module_0_stmts.
Proof.
 rewrite -gates. apply (selected_nth_member (@Sskip VarOrder.T) _ [::21569;21570]).
 move=> i H. exact (N.all_list_member _ _ _ _ gate_bound H).
Qed.
Section Capture.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation x:=(C.current_values state).
Lemma enabled:active x 75994%num=true ->Store.acc 8367%num x=from_nat 3 3 ->
 Store.acc 76041%num x=[::true].
Proof.
 move=> On Unit. rewrite (n75994 snap) (n75993 snap) (n76497 snap) in On.
 have /andP[Live Clear]:=On.
 rewrite (proj1 (CSRPortUnitRetire.CSRPortUnitRetire.front snap)) Unit (b8409 snap) (b8351 snap).
 by rewrite Live (negbTE Clear).
Qed.
Lemma capture:active x 75994%num=true ->
 (irq x=true -> Store.acc 8367%num x=from_nat 3 3) ->
 safe x=(~~irq x || zero x).
Proof.
 move=> On Unit.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _
   (CSRPortTrapPulse.CSRPortTrapPulse.member lo_module_0_stmt_20744 ltac:(right;by left))) Logic.eq_refl.
 change (TE.vtyp 77856%num te=Fuint 1) in T.
 change (Store.acc 77856%num x=C.fit (Fuint 1) [::irq x]) in V.
 have N0:=S.nodes snap _ _ (member lo_module_0_stmt_21569 ltac:(by left)).
 have N1:=S.nodes snap _ _ (member lo_module_0_stmt_21570 ltac:(right;by left)).
 have P:=CSRPortTrapLogic.CSRPortTrapLogic.binary _ _ _ _ _ _ _ _ _ _ N0 T (t75994 snap).
 have Ty:=proj1 N0. cbn [LoFirrtl.type_of_fexpr] in Ty. rewrite T (t75994 snap) in Ty.
 change (TE.vtyp 77855%num te=Fuint 1) in Ty.
 have Q:=CSRPortTrapLogic.CSRPortTrapLogic.binary _ _ _ _ _ _ _ _ _ _ N1 Ty (t76041 snap).
 rewrite /safe Q P V (b75994 snap) On.
 case I:(irq x);first by rewrite (enabled On (Unit I)).
 rewrite (b76041 snap). by case:(active x 76041%num).
Qed.
Lemma off:irq x=false ->even_off x.
Proof.
 rewrite /irq (CSRPortAsyncBits.CSRPortAsyncBits.pack78542 snap).
 cbn [foldr]. move=> H. repeat rewrite Bool.orb_false_iff in H.
 unfold even_off. tauto.
Qed.
Lemma only:zero x=true ->even_off x ->irq x=false.
Proof.
 rewrite /zero /irq (CSRPortAsyncBits.CSRPortAsyncBits.pack78542 snap).
 move=> /andP[A /andP[B /andP[C0 /andP[D /andP[E /andP[F0 _]]]]]] [-> [-> [-> [-> [-> ->]]]]].
 cbn [foldr]. by rewrite /active A B C0 D E F0.
Qed.
Theorem exact_irq:active x 75994%num=true ->
 (irq x=true -> Store.acc 8367%num x=from_nat 3 3) ->
 (irq x=false <->safe x=true /\ even_off x).
Proof.
 move=> On Unit. rewrite (capture On Unit).
 split;first by move=> Q;split;[rewrite Q|exact (off Q)].
 move=> [Safe No]. case I:(irq x);last reflexivity.
 rewrite I in Safe. have Q:=only Safe No. by rewrite I in Q.
Qed.
End Capture.
Print Assumptions exact_irq.
End EventReplayIRQCapture.
