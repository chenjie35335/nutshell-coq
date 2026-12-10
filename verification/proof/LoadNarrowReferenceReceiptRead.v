From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require LoadReceiptNarrowOffsetBeforeValid LoadSelectedNarrowRecordedInstruction MemoryReceiptNarrowInstructionWidth MemoryReceiptNarrowCapturedAlignment ReferenceNarrowAlignmentAddress ReferenceNarrowLoadOperandSum ReferenceNarrowLoadDataShape ReferenceNarrowLoadDataMasks ReferenceNarrowLoadReceiptData LoadReferenceReceiptHead ReferenceMemoryForwardValidAddress ReferenceMemoryForwardValidRows.
Module LoadNarrowReferenceReceiptRead.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module H:=LoadDataReceiptHistory.LoadDataReceiptHistory.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module O:=DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.
Module K:=DUTLoadFormatGuards.DUTLoadFormatGuards.
Module NS:=ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.
Module Shape:=ReferenceNarrowLoadDataShape.ReferenceNarrowLoadDataShape.
Module N:=DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.
Module Width:=MemoryReceiptNarrowInstructionWidth.MemoryReceiptNarrowInstructionWidth.
Module Align:=MemoryReceiptNarrowCapturedAlignment.MemoryReceiptNarrowCapturedAlignment.
Module Select:=LoadSelectedNarrowRecordedInstruction.LoadSelectedNarrowRecordedInstruction.
Module Prefix:=LoadReceiptNarrowOffsetBeforeValid.LoadReceiptNarrowOffsetBeforeValid.
Module LD:=ReferenceLDDataShape.ReferenceLDDataShape.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Theorem actual_receipt_read_cases kind choices inputs initial k older i0 s0 i1 s1
 (before:V.edge_view choices(F.Cycle k)older i0 s0)
 (after:V.edge_view choices(F.Cycle k.+1)s0 i1 s1)
 tokens stores events entry records cache query output:
 ledger_history choices k s0 tokens stores events ->
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
  (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 H.history choices k s0 tokens stores entry records ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history Q.LoadQueue choices initial
  (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k s0 tokens stores entry(H.erase records)cache query output ->
 R.eval_module choices(F.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc(NS.guard kind)(A.lane_store after))=false ->
 (is_zero(Store.acc 1297%num(A.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(V.view_state before)) ->
 records=[::] \/exists label value tail,records=(label,value)::tail /\
 match label with None=>True|Some captured=>exists owner issue,
 J.capture_token captured=Some owner /\stores owner=Some issue /\
 (T.checker_token(T.advance_tokens k(A.lane_store before)tokens)<>Some owner \/
  (is_zero(Store.acc 8781%num(A.lane_store after))=false /\
   low 3(Store.acc(Shape.address kind)(A.lane_store after))=low 3(O.captured_address captured) /\
   Store.acc(Shape.leaf kind)(A.lane_store after)=N.calculate kind(LD.read_shift(O.captured_address captured)value)))end.
Proof.
 move=>Ledger Initialize Along History Trace Evaluate Selected IH.
 destruct records as[|[label value]tail];first by left.
 right. exists label,value,tail. split;first reflexivity.
 destruct label as[captured|];last exact Logic.I.
 have Unblocked:=Select.selected_unblocked kind after Selected.
 have[owner[issue[Token[Recorded Cases]]]]:=@Prefix.actual_member_narrow_offset_before_reference_valid
  choices k older i0 s0 i1 s1 before after tokens stores events kind inputs initial entry((Some captured,value)::tail)cache query output
  Ledger Initialize Along History Trace Evaluate Selected Unblocked IH captured value(or_introl erefl).
 exists owner,issue. split;first exact Token. split;first exact Recorded.
 have[checker[Slot Reset]]:=Select.selected_owner_reset kind choices k older i0 s0 i1 s1 tokens stores events Ledger before after Evaluate Selected.
 case Equal:(checker==owner).
 - move/eqP:Equal=>Same. subst checker. right.
   have WB:T.wb_token tokens=Some owner.
   { change((if is_zero(Store.acc 7922%num(A.lane_store before))then T.wb_token tokens else None)=Some owner)in Slot.
     case Z:(is_zero(Store.acc 7922%num(A.lane_store before)))in Slot;[exact Slot|discriminate Slot]. }
   have Low:low 3(Store.acc(Shape.address kind)(A.lane_store after))=low 3(O.captured_address captured).
   { destruct Cases as[Different|Low];last exact Low. exfalso. exact(Different Slot). }
   have Pattern:=Select.selected_same_wb_instruction kind choices k older i0 s0 i1 s1 tokens stores events before after owner issue Ledger Evaluate Selected WB Recorded.
   have Member:List.In(Some captured)(H.erase((Some captured,value)::tail))by left.
   have Size:=Width.same_actual_narrow_receipt_width kind Q.LoadQueue choices inputs initial k s0 tokens stores entry(H.erase((Some captured,value)::tail))cache query output captured owner issue Initialize Along Trace Member Token Recorded Pattern.
   have Queue:=H.erase_history choices k s0 tokens stores entry((Some captured,value)::tail)History.
   have[Age Witness]:=EXMemoryReportQueueWitness.EXMemoryReportQueueWitness.actual_capture_member Q.LoadQueue choices k s0 tokens stores entry(H.erase((Some captured,value)::tail))captured Queue Member.
   have CapturedAligned:=Align.witnessed_narrow_captured_address_aligned kind choices stores captured Witness Size.
   have Bits:Align.alignment_bits kind<= 3 by destruct kind.
   have LowBits:=f_equal(low(Align.alignment_bits kind))Low.
   rewrite !low_low in LowBits;last exact Bits;last exact Bits.
   have AddressAligned:low(Align.alignment_bits kind)(Store.acc(Shape.address kind)(A.lane_store after))=zeros(Align.alignment_bits kind)by rewrite LowBits CapturedAligned.
   have Required:=ReferenceNarrowAlignmentAddress.ReferenceNarrowAlignmentAddress.actual_required_alignment after kind AddressAligned.
   have Checker:=Select.checker_active kind after Selected.
   have Row:List.In(NS.guard kind,ReferenceMemoryForwardValidRows.ReferenceMemoryForwardValidRows.row_alignment(Width.refrow kind))(ReferenceMemoryForwardValidCore.ReferenceMemoryForwardValidCore.rows false).
   { destruct kind;vm_compute;tauto. }
   have Read:=ReferenceMemoryForwardValidAddress.ReferenceMemoryForwardValidAddress.actual_valid_from_class after false(NS.guard kind)(ReferenceMemoryForwardValidRows.ReferenceMemoryForwardValidRows.row_alignment(Width.refrow kind))Row Checker Selected Required.
   split;first exact Read. split;first exact Low.
   have Head:=LoadReferenceReceiptHead.LoadReferenceReceiptHead.actual_reference_head_cases choices k older i0 s0 i1 s1 tokens stores entry((Some captured,value)::tail)before after History Evaluate.
   destruct Head as[Empty|[other_label[other_value[other_tail[Records Raw]]]]];first discriminate Empty.
   have SameValue:=f_equal(fun rs=>snd(head(None,zeros 64)rs))Records.
   change(value=other_value)in SameValue. rewrite -SameValue Read in Raw.
   rewrite(ReferenceNarrowLoadDataMasks.ReferenceNarrowLoadDataMasks.actual_response_leaf after kind)Raw.
   unfold LD.read_shift. by rewrite Low.
 - left. move=>Same. rewrite Slot in Same. injection Same as SameOwner.
   have Eq:checker==owner by apply/eqP;exact SameOwner.
   by rewrite Eq in Equal.
Qed.
End LoadNarrowReferenceReceiptRead.
Print Assumptions LoadNarrowReferenceReceiptRead.actual_receipt_read_cases.
