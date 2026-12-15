From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryHeadWidthOwnerCases MemoryWidthEnableReferenceValid MemoryWidthAssertionBridge ReferenceMemoryWidthFromMask.
Module MemoryWidthEnabledOwnerClassification.
Import EXMemoryHeadWidthOwnerCases.EXMemoryHeadWidthOwnerCases.



Definition assertion_index q:nat:=match q with MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue=>81|MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue=>78 end.
Definition assertion_enable q:=match q with MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue=>lo_assert_81_enable|MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue=>lo_assert_78_enable end.
Definition predicate_id q:VarOrder.T:=match q with MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue=>8779%num|MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue=>8772%num end.
Definition physical_width q store:=Store.acc(MemoryQueueCheckerHead.MemoryQueueCheckerHead.checker_wire(MemoryQueueAcceptedReportedWidth.MemoryQueueAcceptedReportedWidth.width_field q))store.
(* All legal masks of the same width are considered, including signed and
   unsigned loads and compressed forms. This is not an opcode restriction. *)
Definition same_width_match head_descriptor word:=List.existsb(fun d=>
 (ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selected_width d==ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selected_width head_descriptor) && (andB word(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask d)==ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal d))DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors.
Lemma same_width_witness head_descriptor word:
 same_width_match head_descriptor word=true ->exists d,
 List.In d DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors /\ ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selected_width d=ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selected_width head_descriptor /\ andB word(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask d)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal d.
Proof.
 unfold same_width_match. move=>Match. apply List.existsb_exists in Match as[d[Member Both]].
 move/andP:Both=>[/eqP Width /eqP Pattern]. exists d;exact(conj Member(conj Width Pattern)).
Qed.
Definition unresolved_owners q k before_store after_store tokens stores labels:Prop:=
 exists captured tail hid cid head_issue checker_issue descriptor,
 labels=Some captured::tail /\ NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some hid /\
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(current_tokens k before_store tokens)=Some cid /\ hid<>cid /\
 current_stores k before_store stores hid=Some head_issue /\
 current_stores k before_store stores cid=Some checker_issue /\
 Store.acc 14936%num after_store=low 32(Store.acc 8378%num checker_issue) /\
 List.In descriptor DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors /\
 andB(low 32(Store.acc 8378%num head_issue))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask descriptor)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal descriptor /\
 DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured)(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store captured)=from_nat 7(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selected_width descriptor) /\
 same_width_match descriptor(low 32(Store.acc 14936%num after_store))=false /\
 physical_width q after_store=DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured)(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store captured) /\
 owner_location(current_tokens k before_store tokens)hid.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma predicate_from_equal q {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 physical_width q(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc(NutProof.EXMemoryHeadReferenceWidth.EXMemoryHeadReferenceWidth.reference_width q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc(predicate_id q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 destruct q;move=>Equal.
 - exact(MemoryWidthAssertionBridge.MemoryWidthAssertionBridge.read_predicate view Equal).
 - exact(MemoryWidthAssertionBridge.MemoryWidthAssertionBridge.write_predicate view Equal).
Qed.
(* This theorem uses the original generated enable; reference memory valid
   is derived internally, not imposed as an extra environment assumption. *)
Theorem enabled_predicate_or_actual_owner_class_gap q choices inputs initial k older i0 previous i1 states
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 previous)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)previous i1 states)
 tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 NutProof.EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older i0 previous before tokens stores entry labels cache query output ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]previous i1 false=Some states ->
 labels<>[::] ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)[::](LoFormalExpr.LoFormalExpr.PropertyEnable(assertion_index q))lo_module_0_ports lo_module_0_stmts(assertion_enable q)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after) ->
 Store.acc(predicate_id q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=[::true] \/
 unresolved_owners q k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)tokens stores labels.
Proof.
 move=>Initialize Along E Run Nonempty Enabled.
 have Valid:is_zero(Store.acc(NutProof.EXMemoryHeadReferenceWidth.EXMemoryHeadReferenceWidth.reference_valid q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false.
 { destruct q.
   - exact(MemoryWidthEnableReferenceValid.MemoryWidthEnableReferenceValid.read_enable_valid after Enabled).
   - exact(MemoryWidthEnableReferenceValid.MemoryWidthEnableReferenceValid.write_enable_valid after Enabled). }
 have[captured[tail[Head[Width[Unblocked Cases]]]]]:=actual_head_width_or_distinct_owners q choices inputs initial k older i0 previous i1 states before after tokens stores entry labels cache query output Initialize Along E Run Nonempty Valid.
 destruct Cases as[Equal|[hid[cid[his[cis[Token[Owner[Different[HeadAt[CheckerAt[Decoded[Legal Location]]]]]]]]]]]].
 - left;exact(predicate_from_equal q after Equal).
 - have LegalCopy:=Legal.
   destruct LegalCopy as[actual_id[actual_issue[descriptor[ActualToken[ActualAt[Member[Function[Pattern WidthFormat]]]]]]]].
   rewrite Token in ActualToken. injection ActualToken as SameID. subst actual_id.
   rewrite HeadAt in ActualAt. injection ActualAt as SameIssue. subst actual_issue.
   case Match:(same_width_match descriptor(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.source_word after)).
   + have[d[DM[SameWidth WordMatch]]]:=same_width_witness descriptor(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.source_word after)Match.
     have Reference:Store.acc(NutProof.EXMemoryHeadReferenceWidth.EXMemoryHeadReferenceWidth.reference_width q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 7(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selected_width descriptor).
     { rewrite <-SameWidth. destruct q.
       - exact(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.read_valid_width after d DM WordMatch Valid).
       - exact(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.write_valid_width after d DM WordMatch Valid). }
     left;apply(predicate_from_equal q after).
     change(physical_width q(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc(NutProof.EXMemoryHeadReferenceWidth.EXMemoryHeadReferenceWidth.reference_width q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)).
     rewrite /physical_width Width WidthFormat Reference. reflexivity.
   + right;exists captured,tail,hid,cid,his,cis,descriptor.
     split;first exact Head. split;first exact Token. split;first exact Owner.
     split;first exact Different. split;first exact HeadAt. split;first exact CheckerAt.
     split;first exact Decoded. split;first exact Member. split;first exact Pattern.
     split;first exact WidthFormat. split;first exact Match.
     split;[exact Width|exact Location].
Qed.
Print Assumptions enabled_predicate_or_actual_owner_class_gap.
End MemoryWidthEnabledOwnerClassification.
