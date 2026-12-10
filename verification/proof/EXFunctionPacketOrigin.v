From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import EXFunctionHistoryRaw EXFunctionIssueWitness DUTQueueFunctionOriginIssue.
Module EXFunctionPacketOrigin.
Lemma history_has_recorded_store choices k states tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 forall id, EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id ->
 exists store, stores id=Some store.
Proof.
 intro History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores v0 v1 History IH Evaluate].
 - intros id Slot. discriminate Slot.
 - have [last [_ [Bound _]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order
     choices k s0 tokens (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens
       choices k s0 tokens stores History).
   unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens.
   cbn [EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token].
   intros id.
   case: (is_zero(Store.acc (1297%num)(ActualRegisterLane.ActualRegisterLane.lane_store v0))); last discriminate.
   case: (is_zero(Store.acc (8381%num)(ActualRegisterLane.ActualRegisterLane.lane_store v0))); last discriminate.
   case Capture:(is_zero(Store.acc (8324%num)(ActualRegisterLane.ActualRegisterLane.lane_store v0))).
   + case: (is_zero(Store.acc (8256%num)(ActualRegisterLane.ActualRegisterLane.lane_store v0))); last discriminate.
     intro Slot. have [store At]:=IH id Slot. exists store.
     rewrite (EXFunctionHistory.EXFunctionHistory.record_issue_old k _ stores _ id Bound Slot). exact At.
   + move=>[= <-]. exists (ActualRegisterLane.ActualRegisterLane.lane_store v0).
     exact (EXFunctionHistory.EXFunctionHistory.record_issue_new k _ stores Capture).
Qed.
Theorem history_same_packet_origin choices k states tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 forall id, EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id ->
 exists store origin,
 stores id=Some store /\
 Store.acc (8378%num) store=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value 0 origin /\
 Store.acc (8336%num) store=DUTQueueFunctionOrigin.DUTQueueFunctionOrigin.field_value origin.
Proof.
 intros History id Slot.
 have [store At]:=history_has_recorded_store choices k states tokens stores History id Slot.
 have [origins [_ Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources
   choices k states tokens stores History.
 have [older [inputs [past [pastorigins [view [Past [Same Capture]]]]]]]:=Witness id store At.
 have [position [_ [Word Function]]]:=DUTQueueFunctionOriginIssue.DUTQueueFunctionOriginIssue.same_origin_instruction_function
   choices id older inputs past pastorigins view Past.
 exists store,(pastorigins position). split; first exact At.
 rewrite Same. exact (conj Word Function).
Qed.
Print Assumptions history_same_packet_origin.
End EXFunctionPacketOrigin.
