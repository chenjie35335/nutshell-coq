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
Module CSRPortEventTrace.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ActualFlatEdgeView ActualRegisterLane PCPortQueue.PCPortQueue
 CSRPortEventQueueRead.CSRPortEventQueueRead CSRPortEventQueueBanks.CSRPortEventQueueBanks.
Import CSRPortEventQueuePush.CSRPortEventQueuePush.
Import CSRPortEventQueueStep.CSRPortEventQueueStep.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp R.eval_module.
Lemma initialized f choices sample states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] sample true = Some states ->
 exists st, C.state_at [::] states = Some st /\
 Store.acc (reg f) (C.current_values st) = zeros (width f) /\
 Store.acc (reg f) (C.next_registers st) = zeros (width f).
Proof.
 move=> Init.
 have /andP[_ /andP[_ /andP[_ /andP[_ /andP[Q /andP[_ Frame]]]]]] :=
   N.all_list_member _ _ _ _ checked (listed f).
 exact (RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1 [::lo_module_0] (0%num)
    [::] [::] sample states _ _ _ _ _ _ _ nutcore_top_lookup (declared f) Q Frame Init).
Qed.
Lemma execution choices initial xs states stores :
 RFObservation.logged choices initial xs states stores -> ProtocolRun.execute choices initial xs states.
Proof.
 move=> Log. induction Log as [|p prev tail sample states st Log IH Eval Root];first reflexivity.
 unfold ProtocolRun.execute in IH |- *.
 rewrite -cats1 R.execute_samples_append add0n IH. exact (f_equal (fun outcome:option C.circuit_state => match outcome with Some s => Some s | None => None end) Eval).
Qed.
Definition slot_at s:=
 match Store.acc 312%num s with
 | [::true;true]=>E | [::false;true]=>D | [::true;false]=>B | _=>A end.
Lemma positioned s f:Store.acc 312%num s=index f -> slot_at s=f.
Proof. by rewrite /slot_at=>->;destruct f. Qed.
Definition origin past:= match RFCSRIssue.issued past with
 | Some issue=>RFCSRPush.issued (slot_at issue) past | None=>None end.
Definition bit z (d:option (Store.t*bool)):=match d with Some (packet,p)=>decoded z p packet | None=>zeros 1 end.
Lemma stored choices init start xs states past :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs states past ->
 forall phase sample final (u:edge_view choices phase states sample final) f z,
 retained (z,f) (lane_store u)=bit z (RFCSRPush.written f past).
Proof.
 move=> Init Log. induction Log as [|pre prev prior i next0 st Log IH Eval Root];move=>phase sample final u f z.
 - have [q [Start [_ Val]]]:=initialized (z,f) _ _ _ Init.
   rewrite /retained /fitted (carry u _ _ Start) Val. by destruct z.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. have Same:=Some_inj Root. subst st.
 change (retained (z,f) (lane_store u)=bit z (RFCSRPush.written f (lane_store v::prior))).
 cbn [RFCSRPush.written].
 case Rst:(is_zero (Store.acc 2%num (lane_store v)));last exact (cleared v u (z,f) Rst).
 have Tag:select_source f (lane_store v) (view_types v)=RFCSRPush.select f (lane_store v):=
   RFCSRPush.port (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v) f.
 rewrite (step v u f Rst z) Tag. case:(RFCSRPush.select f (lane_store v))=>[q|];first reflexivity.
 exact (IH _ _ _ v f z).
Qed.
Definition field_for b:=match b with
 | CSRPortEventBanks.CSRPortEventBanks.F76000=>Flag0
 | CSRPortEventBanks.CSRPortEventBanks.F76001=>Flag1
 | CSRPortEventBanks.CSRPortEventBanks.F76002=>Flag2
 | CSRPortEventBanks.CSRPortEventBanks.F76003=>Flag3
 | CSRPortEventBanks.CSRPortEventBanks.F76004=>Flag4
 | CSRPortEventBanks.CSRPortEventBanks.F76005=>Flag5
 | CSRPortEventBanks.CSRPortEventBanks.F76006=>Flag6
 | CSRPortEventBanks.CSRPortEventBanks.F76007=>Flag7
 | CSRPortEventBanks.CSRPortEventBanks.F76008=>Flag8
 | CSRPortEventBanks.CSRPortEventBanks.F76009=>Flag9
 | CSRPortEventBanks.CSRPortEventBanks.F76010=>Flag10
 | CSRPortEventBanks.CSRPortEventBanks.F76011=>Flag11
 | CSRPortEventBanks.CSRPortEventBanks.F76012=>Flag12
 | CSRPortEventBanks.CSRPortEventBanks.F76013=>Flag13
 | CSRPortEventBanks.CSRPortEventBanks.F76014=>Flag14
 | CSRPortEventBanks.CSRPortEventBanks.F76015=>Flag15
 | CSRPortEventBanks.CSRPortEventBanks.F76016=>Flag16
 | CSRPortEventBanks.CSRPortEventBanks.F76017=>Flag17
 | CSRPortEventBanks.CSRPortEventBanks.F76018=>Flag18
 | CSRPortEventBanks.CSRPortEventBanks.F76019=>Flag19
 | CSRPortEventBanks.CSRPortEventBanks.F76020=>Flag20
 | CSRPortEventBanks.CSRPortEventBanks.F76023=>Flag22
 | CSRPortEventBanks.CSRPortEventBanks.F76026=>Flag24
 | CSRPortEventBanks.CSRPortEventBanks.F76027=>Flag25
 | CSRPortEventBanks.CSRPortEventBanks.F76028=>Flag26
 | CSRPortEventBanks.CSRPortEventBanks.F76029=>Flag27
 end.
Lemma source b:output (field_for b)=CSRPortEventBanks.CSRPortEventBanks.source b.
Proof. by destruct b. Qed.
Lemma width1 z: bits_of z = 1.
Proof. by destruct z. Qed.
Theorem captured choices init start xs states past :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs states past ->
 forall phase sample final (u:edge_view choices phase states sample final) b,
 CSRPortEventCapture.CSRPortEventCapture.held b (lane_store u)=bit (field_for b) (origin past).
Proof.
 move=> Init Log. induction Log as [|pre prev prior i next0 st Log IH Eval Root];move=>phase sample final u b.
 - exact (CSRPortEventOrigin.CSRPortEventOrigin.history _ _ _ _ _ _ Init (RFObservation.empty choices start) _ _ _ u b).
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. have Same:=Some_inj Root. subst st.
 change (CSRPortEventCapture.CSRPortEventCapture.held b (lane_store u)=bit (field_for b) (origin (lane_store v::prior))).
 rewrite (CSRPortEventCapture.CSRPortEventCapture.step v u b) /CSRPortEventCapture.CSRPortEventCapture.captured.
 unfold origin. cbn [RFCSRIssue.issued RFCSRPush.issued].
 case En:(is_zero (Store.acc 8924%num (lane_store v)));first exact (IH _ _ _ v b).
 have [f Pos]:=CSRPortQueueCursor.CSRPortQueueCursor.cursor _ _ _ _ Init _ _ _ _ v (execution _ _ _ _ _ Log).
 rewrite (positioned _ _ Pos) /CSRPortEventCapture.CSRPortEventCapture.fresh -(source b)
   (joint (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v) f Pos (field_for b)).
 have Q:=stored _ _ _ _ _ _ Init Log _ _ _ v f (field_for b).
 change (C.fit (Fuint (bits_of (field_for b))) (Store.acc (lane (field_for b) f) (lane_store v))=
   bit (field_for b) (RFCSRPush.written f prior)) in Q.
 rewrite Q.
 have W:CSRPortEventBanks.CSRPortEventBanks.width b = bits_of (field_for b) by destruct b.
 rewrite W. case:(RFCSRPush.written f prior)=>[[pkt port]|].
 - by rewrite /bit /decoded /fitted fitted_twice.
 by rewrite width1.
Qed.
Print Assumptions captured.
End CSRPortEventTrace.
