From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCFetchActivePendingHistory IMCFetchRequestConsumeAnchor IMCFetchRequestHeadChainFields
  IMCWait2RequestAnchorSpan IMCPCWait2SavedInverse IMCWait2ActualProducer IMCPCActualSuccessorLedger.
From NutProof Require IMCExceptionCrossingReady.
Module IMCExceptionWait2Packet.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.
Import IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.
Import IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.
Local Opaque lo_module_0_stmts lo_module_0_ports TE.vtyp Store.acc LoFormalCircuit.LoFormalCircuit.eval_module.

(* Both fields belong to the actual packet at offset six.  There is no
   comparison with the eventual continuation packet in this predicate. *)
Definition source_packet (store:Store.t) :=
 nth false(Store.acc 46500%num store)3=true /\
 extract 38 3(Store.acc 46564%num store)=succB(extract 38 3(Store.acc 46566%num store)).
Definition packet_check cause :=
 match cause with
 |Wait2Upper _ store _ _ => source_packet store
 |other => raw_compatibility other
 end.

Lemma queue_clear choices (current:point choices):
 IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(point_store choices current)=false ->
 Store.acc 46399%num(point_store choices current)=[::false] /\
 Store.acc 46316%num(point_store choices current)=[::false].
Proof.
 move=>Clear.
 have [Reset Redirect]:=IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel_false _ Clear.
 unfold point_store in Reset,Redirect |- *. split.
 - rewrite (proj1(FetchResetAliases.FetchResetAliases.actual_equal (actual choices current))) in Reset.
   have Width:size(Store.acc 46399%num(ActualRegisterLane.ActualRegisterLane.lane_store(actual choices current)))= 1
     by rewrite (FetchResetAliases.FetchResetAliases.queue_reset_equal(actual choices current))
       (FetchResetAliases.FetchResetAliases.core_source(actual choices current))
       ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
   have [b Word]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_one _ Width.
   rewrite Word in Reset. destruct b;[discriminate Reset|exact Word].
 - by rewrite (proj1(FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes(actual choices current))) Redirect.
Qed.

Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (reset_sample:seq (VarOrder.T*bits)) (initial:LoCircuit.LoCircuit.circuit_state) (whole:seq (seq (VarOrder.T*bits))).
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
  1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial.
Hypothesis Legal:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole.

Theorem resumed_packet current ledger id store records:
 IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.history choices initial whole current ledger ->
 IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.saved_source ledger=Some(id,store) ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(point_store choices current) ->
 Store.acc 51294%num(point_store choices current)=from_nat 2 2 ->
 nth false(Store.acc 46500%num store)3=true ->
 Store.acc 46566%num(point_store choices current)=Store.acc 46564%num store.
Proof.
 move=>History Saved Run Capture Waiting Seq.
 have [producer [first [rs [Past [Cycle [Value [Clear [Write [Link [Entered Span]]]]]]]]]]:=
   IMCPCWait2SavedInverse.IMCPCWait2SavedInverse.actual_saved_wait2_origin
    choices initial whole current ledger id store History Saved Waiting.
 subst store.
 have [extra [State [Offset [Ordinary [Input _]]]]]:=
   IMCWait2ActualProducer.IMCWait2ActualProducer.actual_producer
     choices initial whole producer first rs Past Link Clear Write Entered.
 have Ready:=IMCExceptionCrossingReady.IMCExceptionCrossingReady.actual_ready
   (actual choices producer) extra State Offset Ordinary Input Seq.
 have [QueueReset QueueFlush]:=queue_clear choices producer Clear.
 have Active:is_zero(Store.acc 46570%num(point_store choices producer))=false by rewrite /point_store Input.
 have [cache [relay [q [seed [pending Trace]]]]]:=
   IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.actual_prefix
     choices reset_sample initial whole producer rs Init Legal Past.
 have Fields:=IMCFetchRequestHeadChainFields.IMCFetchRequestHeadChainFields.actual_head
   choices reset_sample initial whole producer cache relay q seed pending Init Legal Trace Active.
 destruct Fields as(e0 & t0 & i0 & r0 & Queue0 & Tag0 & Accepted & PC & NPC & Tail).
 have Consumed:=IMCFetchRequestConsumeAnchor.IMCFetchRequestConsumeAnchor.actual_consumption
   choices reset_sample initial whole producer first rs cache relay q seed pending
   Init Legal Past Trace Link Active Ready QueueReset QueueFlush.
 destruct Consumed as(e1 & t1 & i1 & r1 & c1 & relay1 & q1 & p1 & Queue1 & Tag1 & After & Chain).
 rewrite Queue0 in Queue1. injection Queue1 as Same _. subst e1.
 rewrite Tag0 in Tag1. injection Tag1 as SameId SameRequest. subst i1 r1.
 have [_ [_ [Valid _]]]:=IMCCaptureControlFacts.IMCCaptureControlFacts.actual_capture
   choices initial whole current records Run Capture.
 rewrite NPC. exact(IMCWait2RequestAnchorSpan.IMCWait2RequestAnchorSpan.actual_input_pc
   choices reset_sample initial whole first current _ c1 relay1 q1 seed p1
   Init Legal Span After Chain ltac:(by rewrite Valid)).
Qed.

(* The entry in the debt list is recovered by inverting its actual birth.
   Neither an arbitrary first state nor a guessed pairing suffices. *)
Lemma born_check k store saved sid src cid cur :
 List.In (Wait2Upper sid src cid cur) (IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born k store saved) ->
 Store.acc 51294%num store=from_nat 2 2 /\ saved=Some(sid,src) /\ cur=store.
Proof.
 rewrite /IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born.
 move=>Member. destruct (List.in_app_or _ _ _ Member) as [Left|Right].
 - destruct (IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num store))
    in Left;cbn[List.In]in Left;intuition discriminate.
 - case W3:(Store.acc 51294%num store==from_nat 2 3) in Right.
   + destruct Right as [Bad|Bad];[discriminate Bad|contradiction].
   + case W2:(Store.acc 51294%num store==from_nat 2 2) in Right.
     * destruct saved as [[id source]|];last contradiction.
       destruct Right as [Eq|Bad];last contradiction.
       inversion Eq;subst. split;first exact (elimT eqP W2). split;reflexivity.
     * destruct (IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.forceb store)
        in Right;cbn[List.In]in Right;intuition discriminate.
Qed.
Theorem from_packet parent child:
 adjacent choices initial whole parent child ->
 forall cause,List.In cause(cell_causes child) -> packet_check cause -> raw_compatibility cause.
Proof.
 move=>Next cause Present Check.
 destruct cause as [n v|n v|sid src cid cur|i a j b];try exact Check.
 destruct Next as [producer [first [captured [records [path [ParentId [ParentStore
   [[Plan] [Span [Run [Capture [ChildId [ChildStore PC]]]]]]]]]]]]].
 destruct Plan as [ledger History [rs RunParent] Link Cap Birth Predicted Sequential].
 rewrite Birth in Present.
 have [Waiting [Source Same]]:=born_check _ _ _ _ _ _ _ Present.
 subst cur. destruct Check as [Seq Upper].
 have Resume:=resumed_packet producer ledger sid src rs History Source RunParent Cap Waiting Seq.
 by rewrite /raw_compatibility Resume Upper.
Qed.
End Run.
End IMCExceptionWait2Packet.
