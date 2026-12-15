From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require LoadReceiptNarrowOffsetBeforeValid LoadSelectedNarrowRecordedInstruction MemoryReceiptNarrowInstructionWidth MemoryReceiptNarrowCapturedAlignment ReferenceNarrowAlignmentAddress ReferenceNarrowLoadOperandSum ReferenceNarrowLoadDataShape ReferenceNarrowLoadDataMasks ReferenceNarrowLoadReceiptData LoadReferenceReceiptHead ReferenceMemoryForwardValidAddress ReferenceMemoryForwardValidRows.
Module LoadNarrowReferenceReceiptRead.



















Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Theorem actual_receipt_read_cases kind choices inputs initial k older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)
 tokens stores events entry records cache query output:
 ledger_history choices k s0 tokens stores events ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.history choices k s0 tokens stores entry records ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial
  (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k s0 tokens stores entry(NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.erase records)cache query output ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc(NutProof.ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.guard kind)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 records=[::] \/exists label value tail,records=(label,value)::tail /\
 match label with None=>True|Some captured=>exists owner issue,
 NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner /\stores owner=Some issue /\
 (NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)<>Some owner \/
  (is_zero(Store.acc 8781%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false /\
   low 3(Store.acc(NutProof.ReferenceNarrowLoadDataShape.ReferenceNarrowLoadDataShape.address kind)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=low 3(NutProof.DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured) /\
   Store.acc(NutProof.ReferenceNarrowLoadDataShape.ReferenceNarrowLoadDataShape.leaf kind)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=NutProof.DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.calculate kind(NutProof.ReferenceLDDataShape.ReferenceLDDataShape.read_shift(NutProof.DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured)value)))end.
Proof.
 move=>Ledger Initialize Along History Trace Evaluate Selected IH.
 destruct records as[|[label value]tail];first by left.
 right. exists label,value,tail. split;first reflexivity.
 destruct label as[captured|];last exact Logic.I.
 have Unblocked:=NutProof.LoadSelectedNarrowRecordedInstruction.LoadSelectedNarrowRecordedInstruction.selected_unblocked kind after Selected.
 have[owner[issue[Token[Recorded Cases]]]]:=@NutProof.LoadReceiptNarrowOffsetBeforeValid.LoadReceiptNarrowOffsetBeforeValid.actual_member_narrow_offset_before_reference_valid
  choices k older i0 s0 i1 s1 before after tokens stores events kind inputs initial entry((Some captured,value)::tail)cache query output
  Ledger Initialize Along History Trace Evaluate Selected Unblocked IH captured value(or_introl erefl).
 exists owner,issue. split;first exact Token. split;first exact Recorded.
 have[checker[Slot Reset]]:=NutProof.LoadSelectedNarrowRecordedInstruction.LoadSelectedNarrowRecordedInstruction.selected_owner_reset kind choices k older i0 s0 i1 s1 tokens stores events Ledger before after Evaluate Selected.
 case Equal:(checker==owner).
 - move/eqP:Equal=>Same. subst checker. right.
   have WB:NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=Some owner.
   { change((if is_zero(Store.acc 7922%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))then NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens else None)=Some owner)in Slot.
     case Z:(is_zero(Store.acc 7922%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)))in Slot;[exact Slot|discriminate Slot]. }
   have Low:low 3(Store.acc(NutProof.ReferenceNarrowLoadDataShape.ReferenceNarrowLoadDataShape.address kind)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=low 3(NutProof.DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured).
   { destruct Cases as[Different|Low];last exact Low. exfalso. exact(Different Slot). }
   have Pattern:=NutProof.LoadSelectedNarrowRecordedInstruction.LoadSelectedNarrowRecordedInstruction.selected_same_wb_instruction kind choices k older i0 s0 i1 s1 tokens stores events before after owner issue Ledger Evaluate Selected WB Recorded.
   have Member:List.In(Some captured)(NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.erase((Some captured,value)::tail))by left.
   have Size:=NutProof.MemoryReceiptNarrowInstructionWidth.MemoryReceiptNarrowInstructionWidth.same_actual_narrow_receipt_width kind NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial k s0 tokens stores entry(NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.erase((Some captured,value)::tail))cache query output captured owner issue Initialize Along Trace Member Token Recorded Pattern.
   have Queue:=NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.erase_history choices k s0 tokens stores entry((Some captured,value)::tail)History.
   have[Age Witness]:=EXMemoryReportQueueWitness.EXMemoryReportQueueWitness.actual_capture_member NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices k s0 tokens stores entry(NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.erase((Some captured,value)::tail))captured Queue Member.
   have CapturedAligned:=NutProof.MemoryReceiptNarrowCapturedAlignment.MemoryReceiptNarrowCapturedAlignment.witnessed_narrow_captured_address_aligned kind choices stores captured Witness Size.
   have Bits:NutProof.MemoryReceiptNarrowCapturedAlignment.MemoryReceiptNarrowCapturedAlignment.alignment_bits kind<= 3 by destruct kind.
   have LowBits:=f_equal(low(NutProof.MemoryReceiptNarrowCapturedAlignment.MemoryReceiptNarrowCapturedAlignment.alignment_bits kind))Low.
   rewrite !low_low in LowBits;last exact Bits;last exact Bits.
   have AddressAligned:low(NutProof.MemoryReceiptNarrowCapturedAlignment.MemoryReceiptNarrowCapturedAlignment.alignment_bits kind)(Store.acc(NutProof.ReferenceNarrowLoadDataShape.ReferenceNarrowLoadDataShape.address kind)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=zeros(NutProof.MemoryReceiptNarrowCapturedAlignment.MemoryReceiptNarrowCapturedAlignment.alignment_bits kind)by rewrite LowBits CapturedAligned.
   have Required:=ReferenceNarrowAlignmentAddress.ReferenceNarrowAlignmentAddress.actual_required_alignment after kind AddressAligned.
   have Checker:=NutProof.LoadSelectedNarrowRecordedInstruction.LoadSelectedNarrowRecordedInstruction.checker_active kind after Selected.
   have Row:List.In(NutProof.ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.guard kind,ReferenceMemoryForwardValidRows.ReferenceMemoryForwardValidRows.row_alignment(NutProof.MemoryReceiptNarrowInstructionWidth.MemoryReceiptNarrowInstructionWidth.refrow kind))(ReferenceMemoryForwardValidCore.ReferenceMemoryForwardValidCore.rows false).
   { destruct kind;vm_compute;tauto. }
   have Read:=ReferenceMemoryForwardValidAddress.ReferenceMemoryForwardValidAddress.actual_valid_from_class after false(NutProof.ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.guard kind)(ReferenceMemoryForwardValidRows.ReferenceMemoryForwardValidRows.row_alignment(NutProof.MemoryReceiptNarrowInstructionWidth.MemoryReceiptNarrowInstructionWidth.refrow kind))Row Checker Selected Required.
   split;first exact Read. split;first exact Low.
   have Head:=LoadReferenceReceiptHead.LoadReferenceReceiptHead.actual_reference_head_cases choices k older i0 s0 i1 s1 tokens stores entry((Some captured,value)::tail)before after History Evaluate.
   destruct Head as[Empty|[other_label[other_value[other_tail[Records Raw]]]]];first discriminate Empty.
   have SameValue:=f_equal(fun rs=>snd(head(None,zeros 64)rs))Records.
   change(value=other_value)in SameValue. rewrite -SameValue Read in Raw.
   rewrite(ReferenceNarrowLoadDataMasks.ReferenceNarrowLoadDataMasks.actual_response_leaf after kind)Raw.
   unfold NutProof.ReferenceLDDataShape.ReferenceLDDataShape.read_shift. by rewrite Low.
 - left. move=>Same. rewrite Slot in Same. injection Same as SameOwner.
   have Eq:checker==owner by apply/eqP;exact SameOwner.
   by rewrite Eq in Equal.
Qed.
End LoadNarrowReferenceReceiptRead.
Print Assumptions LoadNarrowReferenceReceiptRead.actual_receipt_read_cases.
