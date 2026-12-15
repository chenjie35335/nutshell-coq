From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryHeadReferenceWidth EXMemoryCheckerIssueWord EXTokenHistoryValidity EXFunctionHistoryRaw MemoryQueueReferenceCountStep EXMemoryAcceptedFIFOConsumption.
Module EXMemoryHeadWidthOwnerCases.








Definition current_stores k store stores:=EXFunctionHistory.EXFunctionHistory.record_issue k store stores.
Definition current_tokens k store tokens:=NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k store tokens.
Definition owner_location tokens owner:Prop:=
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner \/ NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=Some owner \/
 (NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens<>Some owner /\ NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens<>Some owner).
Lemma owner_location_exhaustive tokens owner:owner_location tokens owner.
Proof.
 unfold owner_location.
 case Ex:(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens==Some owner).
 - left;move/eqP:Ex=>Ex;exact Ex.
 - case WB:(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens==Some owner).
   + right;left;move/eqP:WB=>WB;exact WB.
   + right;right;split;move=>Same;[rewrite Same eqxx in Ex|rewrite Same eqxx in WB];discriminate.
Qed.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
(* The final equality is proved automatically on the matching-owner branch.
   The other branch identifies actual distinct issue owners; it does not
   claim a failed assertion, since different instructions can share width. *)
Theorem actual_head_width_or_distinct_owners q choices inputs initial k older i0 previous i1 states
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 previous)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)previous i1 states)
 tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 NutProof.EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older i0 previous before tokens stores entry labels cache query output ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]previous i1 false=Some states ->
 labels<>[::] ->
 is_zero(Store.acc(NutProof.EXMemoryHeadReferenceWidth.EXMemoryHeadReferenceWidth.reference_valid q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 exists captured tail,
 labels=Some captured::tail /\
 Store.acc(MemoryQueueCheckerHead.MemoryQueueCheckerHead.checker_wire(MemoryQueueAcceptedReportedWidth.MemoryQueueAcceptedReportedWidth.width_field q))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=
 DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured)(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store captured) /\
 ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=false /\
 ((Store.acc(MemoryQueueCheckerHead.MemoryQueueCheckerHead.checker_wire(MemoryQueueAcceptedReportedWidth.MemoryQueueAcceptedReportedWidth.width_field q))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc(NutProof.EXMemoryHeadReferenceWidth.EXMemoryHeadReferenceWidth.reference_width q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)) \/
 exists head_owner checker_owner head_issue checker_issue,
 NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some head_owner /\
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(current_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some checker_owner /\
 head_owner<>checker_owner /\
 current_stores k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)stores head_owner=Some head_issue /\
 current_stores k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)stores checker_owner=Some checker_issue /\
 Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=low 32(Store.acc 8378%num checker_issue) /\
 EXMemoryReportLegalCapture.EXMemoryReportLegalCapture.legal_payload(current_stores k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)stores)captured /\
 owner_location(current_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)head_owner).
Proof.
 move=>Initialize Along E Run Nonempty Valid.
 have Trace:=NutProof.EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older i0 previous before tokens stores entry labels cache query output E.
 have Queue:=EXMemoryTraceQueueLegal.EXMemoryTraceQueueLegal.same_queue_history _ _ _ _ _ _ _ _ _ _ _ _ _ Trace.
 have[e[d[f[iv[Ve[Vd[Vf[Vi[Size Enqueue]]]]]]]]]:=@NutProof.MemoryQueueReferenceCountStep.MemoryQueueReferenceCountStep.labelled_current_occupancy q choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 previous i1 states before after k tokens stores entry labels Queue.
 have NotEmpty:MemoryQueueOccupancy.MemoryQueueOccupancy.empty e d f=false.
 { case Empty:(MemoryQueueOccupancy.MemoryQueueOccupancy.empty e d f);last reflexivity.
   unfold NutProof.MemoryQueueReferenceCountStep.MemoryQueueReferenceCountStep.occupancy_length in Size. rewrite Empty in Size.
   destruct labels as[|label rest].
   - exfalso. apply Nonempty. reflexivity.
   - discriminate Size. }
 have[captured[tail[Head[Legal[Width SameOwnerWidth]]]]]:=NutProof.EXMemoryHeadReferenceWidth.EXMemoryHeadReferenceWidth.same_trace_head_width_transport q choices inputs initial k older i0 previous i1 states tokens stores entry labels cache query output e d f before after Initialize Along Trace Run Ve Vd Vf NotEmpty.
 have NextQueue:=NutProof.EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history_next q choices k older i0 previous i1 states tokens stores entry labels before after Queue Run.
 have NextJoint:=NutProof.EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.projects_same_joint _ _ _ _ _ _ _ _ NextQueue.
 have Origin:=NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.projects_same_origin _ _ _ _ _ _ NextJoint.
 have Active:(is_zero(Store.acc 8774%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false \/is_zero(Store.acc 8781%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false).
 { destruct q;[right;exact Valid|left;exact Valid]. }
 have [CheckerValid[Unblocked Decoded]]:=ReferenceMemoryActiveInstruction.ReferenceMemoryActiveInstruction.active_instruction_unblocked after Active.
 have Slots:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k.+1 states(current_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)
 (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ Origin)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root after).
 destruct Slots as[_[_ CheckerSlot]].
 change(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(current_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens))= ~~is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)))in CheckerSlot.
 rewrite CheckerValid in CheckerSlot.
 case Owner:(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(current_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens))=>[checker_owner|]in CheckerSlot;last discriminate CheckerSlot.
 have[checker_issue[CheckerAt CheckerWord]]:=EXMemoryCheckerIssueWord.EXMemoryCheckerIssueWord.actual_checker_issue_word choices k.+1 states(current_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)(current_stores k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)stores)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after)checker_owner Origin(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root after)Owner.
 have LegalCopy:=Legal.
 destruct LegalCopy as[head_owner[head_issue[descriptor[Token[At DescriptorFacts]]]]].
 exists captured,tail. split;first exact Head. split;first exact Width. split;first exact Unblocked.
 case Equal:(head_owner==checker_owner).
 - left. apply SameOwnerWidth;last exact Valid.
   move/eqP:Equal=>Equal. rewrite /current_tokens in Owner.
   rewrite Owner Token Equal. reflexivity.
 - right. exists head_owner,checker_owner,head_issue,checker_issue.
   split;first exact Token. split;first exact Owner.
   split;first(move=>Same;rewrite Same eqxx in Equal;discriminate Equal).
   split;first exact At. split;first exact CheckerAt.
   split;first by rewrite Decoded CheckerWord.
   split;first exact Legal. exact(owner_location_exhaustive _ _).
Qed.
Print Assumptions actual_head_width_or_distinct_owners.
End EXMemoryHeadWidthOwnerCases.
