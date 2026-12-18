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
Module MemoryPayloadCausesISA.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortEventTrace.CSRPortEventTrace EventPortVector.EventPortVector
 MemoryExceptionRunScope LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Local Notation signals:=CSRPortEventRequests.CSRPortEventRequests.signals.
Local Notation permit:=MemoryPayloadModeMask.allow.
Definition check s i:=let mode:=Store.acc 76658%num s in
 if is_zero (extract i i (MemoryPayloadPermission.delegated s)) then
 permit mode (extract 3 3 (MemoryPayloadPermission.status s)) 2 [::true;true]
 else permit mode (extract 1 1 (MemoryPayloadPermission.status s)) 1 [::true].
Definition mask s:=(((check s 0++(check s 1++check s 2))++(check s 3++(check s 4++check s 5)))++((check s 6++(check s 7++check s 8))++(check s 9++(check s 10++check s 11)))).
Definition blocked (d:option (Store.t*bool)):=match d with
 |Some (pkt,_)=>EventValidIRQSource.disjoint12 (low 12 (Store.acc 76585%num pkt))
    (low 12 (Store.acc 76587%num pkt)) (low 12 (mask pkt))
 |None=>True end.
Lemma actual_mask {choices ph states st te}(snap:S.snapshot choices ph states st te):
 Store.acc 78561%num (C.current_values st)=mask (C.current_values st).
Proof.
 have [D S0]:=MemoryPayloadPermission.actual snap.
 by rewrite (MemoryPayloadModeMask.actual snap) /MemoryPayloadModeMask.mask /MemoryPayloadModeMask.check D S0.
Qed.
Lemma emitted choices initial xs states past:
 RFObservation.logged choices initial xs states past ->
 (EventValidIRQSource.masked (origin past) <-> blocked (origin past)).
Proof.
 move=> Log. case E:(origin past)=>[[pkt p]|];last exact (iff_refl _).
 have [ph [st [te [ends [Snap <-]]]]]:=CSRPortEventPacket.CSRPortEventPacket.logged _ _ _ _ _ _ _ Log E.
 by rewrite /EventValidIRQSource.masked /blocked (actual_mask Snap).
Qed.
Definition conflict stores:Prop:=
 match stores with
 |_::w::v::past=>EventValidOrigins.permits w v=true /\
   (raised (signals v (origin past))=true \/ ~ blocked (origin past))
 |_=>False end.
Lemma same choices initial xs states stores:
 RFObservation.logged choices initial xs states stores ->
 (MemoryPayloadCauses.conflict stores <->conflict stores).
Proof.
 move=> Log. destruct stores as [|y [|w [|v past]]];try exact (iff_refl _).
 have [_p [_s [_k [_uv [Tail _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [_q [_t [_j [_wv [Mid _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 have [p [pre [i [u [Old _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Mid.
 have E:=emitted _ _ _ _ _ Old.
 cbn [conflict MemoryPayloadCauses.conflict].
 split;move=> [Pass [S0|IRQ]];split;try exact Pass;try exact (or_introl S0).
 - right. move=> B. exact (IRQ (proj2 E B)).
 right. move=> B. exact (IRQ (proj1 E B)).
Qed.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Local Notation tick:=(R.observation_phase inputs).
Local Notation final:=(C.final_state result).
Definition failure load:=exists state stores,C.state_at [::] final=Some state /\
 RFObservation.actual_log choices inputs result stores /\ checking load choices tick state /\ conflict stores.
Theorem exact_failure load:claim load choices tick final <-> ~ failure load.
Proof.
 rewrite (MemoryPayloadCauses.exact_failure _ _ _ Run load).
 split;move=> No [st [stores [Root [[start [Init Log]] [On Bad]]]]];apply No;exists st,stores.
 - exact (conj Root (conj (ex_intro _ start (conj Init Log)) (conj On (proj2 (same _ _ _ _ _ Log) Bad)))).
 exact (conj Root (conj (ex_intro _ start (conj Init Log)) (conj On (proj1 (same _ _ _ _ _ Log) Bad)))).
Qed.
Theorem iff84:lo_assert_backend_wbu_checker_checker_assert_3_84 choices tick final <-> ~failure false.
Proof. exact (exact_failure false). Qed.
Theorem iff87:lo_assert_backend_wbu_checker_checker_assert_87 choices tick final <-> ~failure true.
Proof. exact (exact_failure true). Qed.
End Run.
Print Assumptions iff84.
Print Assumptions iff87.
End MemoryPayloadCausesISA.
