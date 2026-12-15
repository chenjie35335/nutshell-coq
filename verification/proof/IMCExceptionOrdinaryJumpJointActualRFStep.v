From NutProof Require IMCExceptionOrdinaryLink IMCExceptionOrdinarySelectedPCWB.

From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require JumpPCRFJointFrontier ReferenceJumpNoExceptionPC IMCNoExceptionActualPoint ActualReferenceReset IMStrictLinkedCheckerWindow LoadLDConditionalLocalStep IMCCompressedLoadObservationControl IMCSelectedLoadStrictDataHead IMStrictLinkedCheckerWindow LoadNarrowReferenceReadKnownWB ReferenceNarrowLoadOperandSum ReferenceNarrowLoadDataShape DUTLoadNarrowFormatSelect.
Module IMCExceptionOrdinaryJumpJointActualRFStep.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Inductive kind:=Direct|Indirect.
Definition operation k:=match k with Direct=>IMPCArithmeticCapture.IMPCArithmeticCapture.OpJAL|Indirect=>IMPCArithmeticCapture.IMPCArithmeticCapture.OpJALR end.
(* Joint is the genuine preceding WB/NEXT-PC plus RF induction state. Its
   full-run preservation is separate; it is not an environment predicate.
   In particular JALR link writeback uses no even-target or MISA_C premise. *)
Theorem actual_joint_rf_step kind choices inputs initial before after records events owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 ledger_history choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before)events ->
 JumpPCRFJointFrontier.JumpPCRFJointFrontier.joint(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before) ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)=Some owner ->
 is_zero(Store.acc(IMPCArithmeticCapture.IMPCArithmeticCapture.guard(operation kind))(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)).
Proof.
 move=>Initialize Domain Past Link Evaluate Ledger Joint Slot Selected Reset.
 have[ex[ex_records[EXExecution[First EXSlot]]]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.previous_ex choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records owner Past Link Slot.
 have LocalEX:=IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.recover choices initial _ ex before after owner Domain First Link Slot.
 have[middle[reference[MiddleStore ReferenceStore]]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.two_views choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)ex before after First Link.
 have SelectedThree:is_zero(Store.acc(IMPCArithmeticCapture.IMPCArithmeticCapture.guard(operation kind))(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false by rewrite ReferenceStore.
 have Unit:=@IMCExceptionOrdinarySelectedPCWB.IMCExceptionOrdinarySelectedPCWB.selected_wb_fu choices inputs initial ex ex_records EXExecution Initialize LocalEX(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)middle reference owner(operation kind)EXSlot SelectedThree.
 rewrite MiddleStore in Unit.
 have[checker[CheckerStore CheckerState]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after Link.
 have Cycle:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after Link.
 have Eval:=Evaluate. rewrite Cycle in Eval.
 have Active:is_zero(Store.acc(IMPCArithmeticCapture.IMPCArithmeticCapture.guard(operation kind))(ActualRegisterLane.ActualRegisterLane.lane_store checker))=false by rewrite CheckerStore.
 pose next_records:=LoadDataReceiptHistory.LoadDataReceiptHistory.advance(MemoryQueueHistory.MemoryQueueHistory.event_of MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices after)(LoadDataQueueContents.LoadDataQueueContents.payload(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))records.
 have Current:LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after next_records:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records Past Link Evaluate.
 have NoException:(is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store checker))=true ->is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store checker))=false ->is_zero(Store.acc 14810%num(ActualRegisterLane.ActualRegisterLane.lane_store checker))=true).
 { rewrite CheckerStore. exact (proj2 (proj2 Domain)). }
 have RefReset:is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store checker))=true by rewrite(ActualReferenceReset.ActualReferenceReset.reference_reset_equal checker)CheckerStore.
 have CheckReset:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store checker))=true by rewrite CheckerStore.
 rewrite -CheckerState. move=>p d PMember DMember Index.
 destruct kind.
 - have Flag:=ReferenceJumpNoExceptionPC.ReferenceJumpNoExceptionPC.jal_success checker Active NoException RefReset.
   apply(proj2(JumpPCRFJointFrontier.JumpPCRFJointFrontier.normal_jal_lane choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before)events Ledger(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)checker p d Joint Eval Active Unit CheckReset PMember DMember Index)).
   rewrite Flag andbF. exact Logic.I.
 - have Flag:=ReferenceJumpNoExceptionPC.ReferenceJumpNoExceptionPC.jalr_success checker Active NoException RefReset.
   apply(proj2(JumpPCRFJointFrontier.JumpPCRFJointFrontier.normal_jalr_lane choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before)events Ledger(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)checker p d Joint Eval Active Unit CheckReset PMember DMember Index)).
   rewrite Flag andbF. exact Logic.I.
Qed.
End IMCExceptionOrdinaryJumpJointActualRFStep.
