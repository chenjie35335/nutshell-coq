From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryTraceQueueLegal ReferenceMemoryActiveInstruction EXMemoryCheckerIssueWord.
Module EXMemoryHeadReferenceWidth.
Definition reference_valid q:VarOrder.T:=match q with MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue=>8781%num|MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue=>8774%num end.
Definition reference_width q:VarOrder.T:=match q with MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue=>9135%num|MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue=>9119%num end.
Lemma legal_payload_record_issue choices k store stores captured:
 EXMemoryReportJointWitness.EXMemoryReportJointWitness.witnessed choices stores captured ->EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle captured<k ->EXMemoryReportLegalCapture.EXMemoryReportLegalCapture.legal_payload stores captured ->
 EXMemoryReportLegalCapture.EXMemoryReportLegalCapture.legal_payload(EXFunctionHistory.EXFunctionHistory.record_issue k store stores)captured.
Proof.
 move=> Witness Age[id[issue[d[Token[At[Member[Function[Pattern Width]]]]]]]].
 have Bound:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.witnessed_token_bound choices stores captured id Witness Token.
 have Earlier:=ltn_trans Bound Age.
 exists id,issue,d. split;first exact Token. split.
 - rewrite(EXMemoryReportJointWitness.EXMemoryReportJointWitness.record_issue_preserves_older k store stores id Earlier). exact At.
 - exact(conj Member(conj Function(conj Pattern Width))).
Qed.
Theorem same_owner_payload_reference_width q choices k states tokens stores phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states)captured:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->EXMemoryReportLegalCapture.EXMemoryReportLegalCapture.legal_payload stores captured ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured ->
 is_zero(Store.acc(reference_valid q)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(reference_width q)(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store captured).
Proof.
 move=> Origin[id[issue[d[Token[At[Member[Function[Pattern Width]]]]]]]]SameOwner Valid.
 have Slot:EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some id by rewrite SameOwner.
 have[actual[Actual Word]]:=EXMemoryCheckerIssueWord.EXMemoryCheckerIssueWord.actual_checker_issue_word choices k states tokens stores(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)id Origin(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)Slot.
 rewrite At in Actual. injection Actual as Equal. subst actual.
 have Active:(is_zero(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false \/is_zero(Store.acc 8781%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false).
 { destruct q;[right;exact Valid|left;exact Valid]. }
 have[Checker[Unblocked Decoded]]:=ReferenceMemoryActiveInstruction.ReferenceMemoryActiveInstruction.active_instruction_unblocked view Active.
 have Match:andB(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.source_word view)(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask d)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal d.
 { unfold ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.source_word. rewrite Decoded Word(low_low _ (leqnn 32)). exact Pattern. }
 rewrite Width. destruct q.
 - exact(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.read_valid_width view d Member Match Valid).
 - exact(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.write_valid_width view d Member Match Valid).
Qed.
Theorem same_trace_head_width_transport q choices inputs initial k older i0 previous i1 states tokens stores entry labels cache query output enq deq full
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 previous)(after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)previous i1 states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous tokens stores entry labels cache query output ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]previous i1 false=Some states ->
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_reg q)(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::enq] ->Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.deq_reg q)(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::deq] ->Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.full_reg q)(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::full] ->
 MemoryQueueOccupancy.MemoryQueueOccupancy.empty enq deq full=false ->
 exists captured tail,labels=Some captured::tail /\
 EXMemoryReportLegalCapture.EXMemoryReportLegalCapture.legal_payload(EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store before)stores)captured /\
 Store.acc(MemoryQueueCheckerHead.MemoryQueueCheckerHead.checker_wire(MemoryQueueAcceptedReportedWidth.MemoryQueueAcceptedReportedWidth.width_field q))(ActualRegisterLane.ActualRegisterLane.lane_store after)=DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store captured) /\
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured ->
 is_zero(Store.acc(reference_valid q)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 Store.acc(MemoryQueueCheckerHead.MemoryQueueCheckerHead.checker_wire(MemoryQueueAcceptedReportedWidth.MemoryQueueAcceptedReportedWidth.width_field q))(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc(reference_width q)(ActualRegisterLane.ActualRegisterLane.lane_store after)).
Proof.
 move=> Initialize Along History Evaluate Ve Vd Vf Nonempty.
 have[captured[tail[First[Legal Width]]]]:=EXMemoryTraceQueueLegal.EXMemoryTraceQueueLegal.nonempty_same_trace_legal_head q choices inputs initial k(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 previous i1 states tokens stores entry labels cache query output enq deq full before after Initialize Along History Evaluate Ve Vd Vf Nonempty.
 have Queue:=EXMemoryTraceQueueLegal.EXMemoryTraceQueueLegal.same_queue_history _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Member:List.In(Some captured)labels by rewrite First;left.
 have[Age Witness]:=EXMemoryReportQueueWitness.EXMemoryReportQueueWitness.actual_capture_member q choices k previous tokens stores entry labels captured Queue Member.
 have NextLegal:=legal_payload_record_issue choices k(ActualRegisterLane.ActualRegisterLane.lane_store before)stores captured Witness Age Legal.
 have NextQueue:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history_next q choices k older i0 previous i1 states tokens stores entry labels before after Queue Evaluate.
 have NextJoint:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.projects_same_joint _ _ _ _ _ _ _ _ NextQueue.
 have NextOrigin:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.projects_same_origin _ _ _ _ _ _ NextJoint.
 exists captured,tail. split;first exact First. split;first exact NextLegal. split;first exact Width.
 move=> SameOwner Valid.
 have Reference:=same_owner_payload_reference_width q choices k.+1 states(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)(EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store before)stores)(LoFormalExpr.LoFormalExpr.Cycle k.+1)previous i1 after captured NextOrigin NextLegal SameOwner Valid.
 rewrite Width Reference. reflexivity.
Qed.
Print Assumptions same_owner_payload_reference_width.
Print Assumptions same_trace_head_width_transport.
End EXMemoryHeadReferenceWidth.
