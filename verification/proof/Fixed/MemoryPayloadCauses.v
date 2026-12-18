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
Module MemoryPayloadCauses.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortEventTrace.CSRPortEventTrace EventPortVector.EventPortVector
 MemoryExceptionRunScope LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Local Notation mask:=EventValidIRQSource.masked.
Local Notation signals:=CSRPortEventRequests.CSRPortEventRequests.signals.
Definition conflict stores:Prop:=
 match stores with
 |_::w::v::past=>EventValidOrigins.permits w v=true /\
   (raised (signals v (origin past))=true \/ ~ mask (origin past))
 |_=>False end.
Lemma disjoint (a b c d e:bool) (m:Prop):
 (e=false <-> m) ->
 ((a=true -> b=true -> c=true -> d=false /\ e=false) <->
  ~(a && b && c=true /\ (d=true \/ ~m))).
Proof.
 move=> E. split.
 - move=> H [/andP[/andP[A B] C] [D|N]].
   + have [Q _]:=H A B C. by rewrite Q in D.
   exact (N (proj1 E (proj2 (H A B C)))).
 move=> H A B C.
 have Pass:a && b && c=true by rewrite A B C.
 split.
 - case D:d;last reflexivity. exfalso. exact (H (conj Pass (or_introl D))).
 case IRQ:e;last reflexivity. exfalso. apply H. split;first exact Pass.
 right. move=> M. have Q:=proj2 E M. by rewrite Q in IRQ.
Qed.
Lemma exact_overlap choices init initial xs states stores:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial ->
 RFObservation.logged choices initial xs states stores ->
 (separate stores <-> ~conflict stores).
Proof.
 move=> Init Log.
 destruct stores as [|y [|w [|v past]]];try exact (conj (fun _ f=>f) (fun _=>I)).
 have [_p [_s [_k [_uv [Tail _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [_q [_t [_j [_wv [Mid _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 have [p [pre [i [u [Old [V [_ Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Mid.
 subst v.
 have Sync:=@CSRPortEventPacked.CSRPortEventPacked.synchronous _ _ _ _ _ _ Init Old _ _ _ u.
 rewrite (CSRPortEventRequests.CSRPortEventRequests.expanded u Eval) in Sync.
 have IRQ:=@EventValidIRQVisible.irq_iff _ _ _ _ _ _ Init Old _ _ _ u.
 have Link:=path_value (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u) _ _ _ _ EventPortCommit.EventPortCommit.accepted.
 have Valid:lsb (Store.acc 75994%num (lane_store u))=lsb (Store.acc 75993%num (lane_store u)).
 { unfold lane_store. rewrite Link. by case:(Store.acc _ _)=>[|[] [|a tl]]. }
 cbn [separate conflict]. rewrite Sync Valid /EventValidOrigins.permits /raised.
 exact (disjoint _ _ _ _ _ _ IRQ).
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
 rewrite (run_iff _ _ _ Run load). split.
 - move=> H [state [stores [Root [[initial [Init Log]] [On Diff]]]]].
   have Clear:=proj1 (exact_overlap _ _ _ _ _ _ Init Log) (H _ _ _ Init Log Root On).
   exact (Clear Diff).
 move=> No initial stores st Init Log Root On.
 apply (proj2 (exact_overlap _ _ _ _ _ _ Init Log)).
 move=> E. apply No. exists st,stores.
 exact (conj Root (conj (ex_intro _ initial (conj Init Log)) (conj On E))).
Qed.
Theorem iff84:lo_assert_backend_wbu_checker_checker_assert_3_84 choices tick final <-> ~failure false.
Proof. exact (exact_failure false). Qed.
Theorem iff87:lo_assert_backend_wbu_checker_checker_assert_87 choices tick final <-> ~failure true.
Proof. exact (exact_failure true). Qed.
End Run.
Print Assumptions iff84.
Print Assumptions iff87.
End MemoryPayloadCauses.
