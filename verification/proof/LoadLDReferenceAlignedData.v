From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require LoadSelectedLDRecordedInstruction LoadReceiptLDOffsetBeforeValid MemoryReceiptLDInstructionWidth MemoryReceiptDoubleCapturedAlignment ReferenceLDAlignmentAddress ReferenceMemoryValidBoolean LoadReferenceReceiptHead ReferenceLDDataShape.
Module LoadLDReferenceAlignedData.













Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.

Lemma aligned_read {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 28347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 28449%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 is_zero(Store.acc 8781%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Selected Aligned.
 have Checker:=LoadRFWriteCompatibility.LoadRFWriteCompatibility.checker_active view Selected.
 have Chosen:NutProof.ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.load_selected(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=true.
 { unfold NutProof.ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.load_selected,NutProof.ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_14715,NutProof.ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_24298,NutProof.ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_24872,NutProof.ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_27261,NutProof.ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_27884,NutProof.ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28443.
   rewrite Selected Aligned.
   case:(is_zero(Store.acc 24204%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));
   case:(is_zero(Store.acc 24778%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));
   case:(is_zero(Store.acc 27167%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));
   case:(is_zero(Store.acc 27790%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity. }
 have Character:=NutProof.ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.load_valid_characterization view.
 rewrite Checker Chosen in Character.
 case Zero:(is_zero(Store.acc 8781%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Character;first discriminate Character.
 exact Zero.
Qed.
Lemma aligned_shift address value:
 low 3 address=zeros 3 ->NutProof.ReferenceLDDataShape.ReferenceLDDataShape.read_shift address value=value.
Proof.
 move=>Aligned. rewrite /NutProof.ReferenceLDDataShape.ReferenceLDDataShape.read_shift Aligned.
 change(shrB 0 value=value). reflexivity.
Qed.

Theorem actual_head_reference_data choices inputs initial k older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)
 tokens stores events entry captured value tail cache query output owner:
 ledger_history choices k s0 tokens stores events ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.history choices k s0 tokens stores entry((Some captured,value)::tail) ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial
  (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k s0 tokens stores entry(NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.erase((Some captured,value)::tail))cache query output ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc 28347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=Some owner ->
 Store.acc 28449%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=[::true] /\
 is_zero(Store.acc 8781%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false /\
 low 3(Store.acc 28509%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=zeros 3 /\
 Store.acc 28499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=value.
Proof.
 move=>Ledger Initialize Along History Trace Evaluate Selected IH Token WB.
 have Unblocked:=LoadSelectedLDRecordedInstruction.LoadSelectedLDRecordedInstruction.selected_unblocked after Selected.
 have[actual[Checker Reset]]:=LoadRFWriteCompatibility.LoadRFWriteCompatibility.selected_owner_reset
  choices k older i0 s0 i1 s1 tokens stores events Ledger before after Evaluate Selected.
 have Slot:=Checker.
 change((if is_zero(Store.acc 7922%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))then NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens else None)=Some actual)in Checker.
 have[_ ResetAlias]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0 before.
 rewrite ResetAlias Reset WB in Checker. injection Checker as Same. subst actual.
 have[candidate[issue[OtherToken[Recorded Cases]]]]:=
  @LoadReceiptLDOffsetBeforeValid.LoadReceiptLDOffsetBeforeValid.actual_member_ld_offset_before_reference_valid
   choices k older i0 s0 i1 s1 before after tokens stores events inputs initial entry((Some captured,value)::tail)cache query output
   Ledger Initialize Along History Trace Evaluate Selected Unblocked IH captured value(or_introl Logic.eq_refl).
 rewrite Token in OtherToken. injection OtherToken as Same. subst candidate.
 destruct Cases as[Different|Low];first by exfalso;apply Different.
 have Pattern:=LoadSelectedLDRecordedInstruction.LoadSelectedLDRecordedInstruction.selected_same_wb_instruction
  choices k older i0 s0 i1 s1 tokens stores events before after owner issue Ledger Evaluate Selected WB Recorded.
 have Member:List.In(Some captured)(NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.erase((Some captured,value)::tail))by left.
 have Width:=MemoryReceiptLDInstructionWidth.MemoryReceiptLDInstructionWidth.same_actual_ld_receipt_width
  NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial k s0 tokens stores entry(NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.erase((Some captured,value)::tail))cache query output
  captured owner issue Initialize Along Trace Member Token Recorded Pattern.
 have Queue:=NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.erase_history choices k s0 tokens stores entry((Some captured,value)::tail)History.
 have[Age Witness]:=EXMemoryReportQueueWitness.EXMemoryReportQueueWitness.actual_capture_member
  NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices k s0 tokens stores entry(NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.erase((Some captured,value)::tail))captured Queue Member.
 have CapturedAligned:=MemoryReceiptDoubleCapturedAlignment.MemoryReceiptDoubleCapturedAlignment.witnessed_double_captured_address_aligned
  choices stores captured Witness Width.
 have AddressAligned:low 3(Store.acc 28509%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=zeros 3 by rewrite Low CapturedAligned.
 have Aligned:=ReferenceLDAlignmentAddress.ReferenceLDAlignmentAddress.aligned_actual_load_address after AddressAligned.
 have Read:=aligned_read after Selected Aligned.
 split;first exact Aligned. split;first exact Read. split;first exact AddressAligned.
 have Head:=LoadReferenceReceiptHead.LoadReferenceReceiptHead.actual_reference_head_cases
  choices k older i0 s0 i1 s1 tokens stores entry((Some captured,value)::tail)before after History Evaluate.
 destruct Head as[Empty|[other_label[other_value[other_tail[Records Raw]]]]];first discriminate Empty.
 have Same:=f_equal(fun rs=>snd(head(None,zeros 64)rs))Records.
 change(value=other_value)in Same. rewrite -Same Read in Raw.
 by rewrite(NutProof.ReferenceLDDataShape.ReferenceLDDataShape.actual_leaf after)Raw(aligned_shift _ _ AddressAligned).
Qed.
Print Assumptions actual_head_reference_data.
End LoadLDReferenceAlignedData.
