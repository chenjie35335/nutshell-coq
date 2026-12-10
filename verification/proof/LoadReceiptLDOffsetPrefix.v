From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require LoadReceiptRequestCause LoadReferenceReceiptHead ReferenceLDDataShape ReferenceLDReceiptData.
From NutProof Require ReferenceRFActiveEffect ReferenceRFEventReads RFPhaseCorrespondence ReferenceBitwiseGuardExclusionBindings.
From NutProof Require ReferenceMemoryLDImmediate ReferenceMemoryLDGuardExclusion ReferenceMemoryAddressLoadArithmetic ReferenceMemoryLoadLeftIndex ReferenceMemoryActiveInstruction.
From NutProof Require DUTMemoryLoadRecordedFields EXMemoryCheckerIssueWord EXIssueOperandSelection RFPhaseDirectSelectedRead RFSelectedRegisterReadAgreement.
Module LoadReceiptLDOffsetPrefix.
Module Cause:=LoadReceiptRequestCause.LoadReceiptRequestCause.
Module H:=LoadDataReceiptHistory.LoadDataReceiptHistory.
Module Head:=LoadReferenceReceiptHead.LoadReferenceReceiptHead.
Module D:=ReferenceLDDataShape.ReferenceLDDataShape.
Module G:=ReferenceMemoryLDGuardExclusion.ReferenceMemoryLDGuardExclusion.
Module B:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Module I:=ReferenceMemoryLDImmediate.ReferenceMemoryLDImmediate.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module W:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.
Module RW:=EXMemoryReportQueueWitness.EXMemoryReportQueueWitness.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module O:=DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module N:=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Lemma ld_mask:G.mask32 B.row_28347=MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.mask.
Proof. vm_compute;reflexivity. Qed.
Lemma ld_literal:G.literal32 B.row_28347=MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.literal 3.
Proof. vm_compute;reflexivity. Qed.
Lemma selected_ld_pattern {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 is_zero(Store.acc 28347%num(A.lane_store view))=false ->
 MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern 3(Store.acc 14936%num(A.lane_store view)).
Proof.
 move=>Active. have Pattern:=G.selected_pattern B.row_28347 view G.selected_member Active.
 by rewrite ld_mask ld_literal in Pattern.
Qed.
Section Actual.
Context {choices cycle older i0 s0 i1 s1}
 (before:V.edge_view choices(F.Cycle cycle)older i0 s0)
 (after:V.edge_view choices(F.Cycle cycle.+1)s0 i1 s1)
 (tokens:T.tokens)(stores:nat->option Store.t)(events:seq ledger_event).
Let next_tokens:=T.advance_tokens cycle(A.lane_store before)tokens.
Let next_stores:=EXFunctionHistory.EXFunctionHistory.record_issue cycle(A.lane_store before)stores.
Theorem actual_ld_offset_cases inputs initial entry records cache query output:
 ledger_history choices cycle s0 tokens stores events ->
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 H.history choices cycle s0 tokens stores entry records ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)cycle s0 tokens stores entry(H.erase records)cache query output ->
 R.eval_module choices(F.Cycle cycle.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc 28347%num(A.lane_store after))=false ->
 (is_zero(Store.acc 1297%num(A.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(V.view_state before)) ->
 records=[::] \/exists label value tail,records=(label,value)::tail /\
 match label with None=>True|Some captured=>exists owner issue,
 J.capture_token captured=Some owner /\stores owner=Some issue /\
 (is_zero(Store.acc 8781%num(A.lane_store after))=true \/
  T.checker_token next_tokens<>Some owner \/
  (low 3(Store.acc 28509%num(A.lane_store after))=low 3(O.captured_address captured) /\
   Store.acc 28499%num(A.lane_store after)=D.read_shift(O.captured_address captured)(ReferenceLDReceiptData.ReferenceLDReceiptData.input_head(A.lane_store after)value)))end.
Proof.
 move=>Ledger Initialize Along History Trace Run Active IH.
 destruct records as[|[label value]tail];first by left.
 right. exists label,value,tail. split;first reflexivity.
 destruct label as[captured|];last exact Logic.I.
 have Linked:=Cause.actual_member_request choices inputs initial cycle s0 tokens stores entry((Some captured,value)::tail)cache query output captured value Initialize Along History Trace(or_introl Logic.eq_refl).
 destruct Linked as[owner[issue[descriptor[reference[Token[At[FU[DM[Function[DP[RM[RWrt[RP[Address Low]]]]]]]]]]]]]].
 exists owner,issue. split;first exact Token. split;first exact At.
 case ReadValid:(is_zero(Store.acc 8781%num(A.lane_store after)));first by left.
 right.
 case Slot:(T.checker_token next_tokens)=>[checker|].
 - case Equal:(checker==owner).
   + move/eqP:Equal=>Equal. subst checker. right.
     have Queue:=H.erase_history choices cycle s0 tokens stores entry((Some captured,value)::tail)History.
     have Member:List.In(Some captured)(H.erase((Some captured,value)::tail))by left.
     have[Age Witness]:=RW.actual_capture_member Q.LoadQueue choices cycle s0 tokens stores entry(H.erase((Some captured,value)::tail))captured Queue Member.
     have OwnerAge:=ltn_trans(W.witnessed_token_bound choices stores captured owner Witness Token)Age.
     have Later:=ledger_next choices cycle older i0 s0 i1 s1 tokens stores events before after Ledger Run.
     have Origin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices cycle.+1 s1 _ _ _ Later.
     have AtNext:next_stores owner=Some issue.
     { by rewrite /next_stores(W.record_issue_preserves_older cycle(A.lane_store before)stores owner OwnerAge)At. }
     have[actual[Recorded Word]]:=EXMemoryCheckerIssueWord.EXMemoryCheckerIssueWord.actual_checker_issue_word choices cycle.+1 s1 next_tokens next_stores(V.view_state after)owner Origin(V.view_root after)Slot.
     rewrite AtNext in Recorded. injection Recorded as Same. subst actual.
     have[Checker[Unblocked Decoded]]:=ReferenceMemoryActiveInstruction.ReferenceMemoryActiveInstruction.active_instruction_unblocked after(or_intror ReadValid).
     have RefPattern:=selected_ld_pattern after Active.
     have Ordinary:MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.ordinary(Store.acc 14936%num(A.lane_store after)).
     { exists 3. split;[reflexivity|exact RefPattern]. }
     have IssuePattern:MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.ordinary(Store.acc 8378%num issue).
     { exists 3. split;first reflexivity.
       unfold MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern in RefPattern|-*.
       rewrite Decoded Word(low_low _ (leqnn 32))in RefPattern. exact RefPattern. }
     have[Kind[DUTIndex Imm]]:=DUTMemoryLoadRecordedFields.DUTMemoryLoadRecordedFields.recorded_load_fields choices cycle.+1 s1 next_tokens next_stores Origin owner issue AtNext FU IssuePattern.
     have RefIndex:=ReferenceMemoryLoadLeftIndex.ReferenceMemoryLoadLeftIndex.actual_load_left_source after Ordinary Checker.
     have Index:Store.acc 21679%num(A.lane_store after)=Store.acc 8099%num issue.
     { rewrite RefIndex DUTIndex Decoded Word. unfold extract. by rewrite(low_low _ (erefl true:20<=32)). }
     have[ex1[wb1[ex2[wb2[Flags Rest]]]]]:=EXIssueOperandSelection.EXIssueOperandSelection.recorded_register_operands choices cycle.+1 s1 next_tokens next_stores Origin owner issue AtNext.
     have Read:=RFPhaseDirectSelectedRead.RFPhaseDirectSelectedRead.selected_read_from_before choices cycle older i0 s0 i1 s1 tokens stores events Ledger before after owner issue ex1 wb1 ex2 wb2 false Run Slot AtNext Flags Kind Index IH.
     have Selected:=RFSelectedRegisterReadAgreement.RFSelectedRegisterReadAgreement.recorded_left_selected choices cycle.+1 s1 next_tokens next_stores Origin owner issue ex1 wb1 ex2 wb2 AtNext Flags Kind.
     rewrite Selected in Read.
     have ImmSame:N.normal_i(Store.acc 8378%num issue)=N.normal_i(Store.acc 14936%num(A.lane_store after)).
     { unfold N.normal_i,N.normal_i_payload.
       rewrite Decoded Word /extract(low_low _ (erefl true:32<=32)). reflexivity. }
     have RefImm:=I.actual_pattern_ld_immediate after(selected_ld_pattern after Active)ReadValid.
     have RefAddress:Store.acc 28509%num(A.lane_store after)=C.fit(Fuint 64)(Cause.request_sum issue).
     { rewrite(ReferenceMemoryAddressLoadArithmetic.ReferenceMemoryAddressLoadArithmetic.bare_load_sum after)RefImm -Read !P.fit_idempotent.
       unfold Cause.request_sum. by rewrite Imm ImmSame. }
     have LowSame:low 3(Store.acc 28509%num(A.lane_store after))=low 3(O.captured_address captured).
     { rewrite RefAddress P.fit_uint_low(low_low _ (erefl true:3<=64)). symmetry. exact Low. }
     split;first exact LowSame.
     have Cases:=Head.actual_reference_head_cases choices cycle older i0 s0 i1 s1 tokens stores entry((Some captured,value)::tail)before after History Run.
     destruct Cases as[Empty|[head_label[head_value[head_tail[Records Raw]]]]];first discriminate Empty.
     have SameValue:=f_equal(fun rs=>snd(head(None,zeros 64)rs))Records.
     change(value=head_value)in SameValue. rewrite -SameValue in Raw.
     rewrite(D.actual_leaf after)Raw.
     unfold D.read_shift,ReferenceLDReceiptData.ReferenceLDReceiptData.input_head.
     by rewrite LowSame.
   + left. move=>Same. injection Same as SameOwner.
     have Eq:checker==owner by apply/eqP;exact SameOwner.
     by rewrite Eq in Equal.
 - left. discriminate.
Qed.
End Actual.
Print Assumptions actual_ld_offset_cases.
End LoadReceiptLDOffsetPrefix.
