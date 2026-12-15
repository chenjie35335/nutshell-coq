From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CompressedLoadSelectedInstruction ReferenceCompressedLoadReceiptData CompressedMemoryRequestVirtualAddress EXMemoryTraceQueueLegal.
Module CompressedLoadReferenceHeadAgreement.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Theorem actual_head_data op choices inputs initial k older i0 s0 i1 s1 tokens stores events entry captured value tail cache query output
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner:
 ledger_history choices k s0 tokens stores events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 LoadDataReceiptHistory.LoadDataReceiptHistory.history choices k s0 tokens stores entry((Some captured,value)::tail) ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k s0 tokens stores entry(LoadDataReceiptHistory.LoadDataReceiptHistory.erase((Some captured,value)::tail))cache query output ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=false ->
 is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=Some owner ->
 Store.acc(ReferenceCompressedLoadDataShape.ReferenceCompressedLoadDataShape.leaf op)(ActualRegisterLane.ActualRegisterLane.lane_store after)=ReferenceCompressedLoadDataShape.ReferenceCompressedLoadDataShape.calculate op(ReferenceLDDataShape.ReferenceLDDataShape.read_shift(DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured)value).
Proof.
 move=>Ledger Initialize Along History Trace Run Load Selected IH Token WB.
 have[checker[Slot ResetBefore]]:=CompressedLoadSelectedInstruction.CompressedLoadSelectedInstruction.selected_owner_reset op choices k older i0 s0 i1 s1 tokens stores events Ledger before after Run Selected.
 have Checker:=Slot.
 change((if is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store before))then EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens else None)=Some checker)in Checker.
 have[_ ResetAlias]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0 before.
 rewrite ResetAlias ResetBefore WB in Checker. injection Checker as Same. subst checker.
 have Queue:=LoadDataReceiptHistory.LoadDataReceiptHistory.erase_history choices k s0 tokens stores entry((Some captured,value)::tail)History.
 have Member:List.In(Some captured)(LoadDataReceiptHistory.LoadDataReceiptHistory.erase((Some captured,value)::tail))by left.
 have[Age Witness]:=EXMemoryReportQueueWitness.EXMemoryReportQueueWitness.actual_capture_member MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices k s0 tokens stores entry _ captured Queue Member.
 have ReachedLabels:=EXMemoryTraceQueueLegal.EXMemoryTraceQueueLegal.same_trace_labels_reached MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k s0 tokens stores entry _ cache query output Trace.
 have Reach:=proj1(List.Forall_forall _ _)ReachedLabels _ Member captured Logic.eq_refl.
 have[issue[Recorded Address]]:=CompressedMemoryRequestVirtualAddress.CompressedMemoryRequestVirtualAddress.actual_request_virtual_address choices inputs initial k older i0 s0 i1 s1 tokens stores events before after owner captured op Ledger Run Slot Selected IH Initialize Along Witness Reach Token.
 have Low:low 3(Store.acc(ReferenceCompressedMemoryVirtualAddress.ReferenceCompressedMemoryVirtualAddress.virtual_leaf op)(ActualRegisterLane.ActualRegisterLane.lane_store after))=low 3(DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured).
 { rewrite Address ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (Logic.eq_refl true:3<=39)). reflexivity. }
 have Data:=ReferenceCompressedLoadReceiptData.ReferenceCompressedLoadReceiptData.actual_head_leaf op choices k older i0 s0 i1 s1 tokens stores entry(Some captured)value tail before after Load History Run Selected.
 by rewrite Data /ReferenceLDDataShape.ReferenceLDDataShape.read_shift Low.
Qed.
End CompressedLoadReferenceHeadAgreement.
