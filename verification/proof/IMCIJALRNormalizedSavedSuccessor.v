From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCNoExceptionTrapClear.
From NutProof Require IMCNoExceptionSelectedPCEXFU JALRThreeViewViewOperands JALRRecordedFunctionModes JALRActualResolvedTarget RFIndexedLowMask BranchPCRFJointResolvedStep ReferenceJALRClearedTarget JALRNormalizedTargetArithmetic JALRRawLowTargetCompatibility ReferenceJumpNoExceptionPC IMNoExceptionPCControl ALUNormalResolvedPriority JumpRedirectTargetTransport IMStrictLinkedCheckerWindow EXTokenHistoryValidity.
Module IMCIJALRNormalizedSavedSuccessor.



















Module Sources.
Definition source_relation:=NutProof.JALRThreeViewViewOperands.JALRThreeViewViewOperands.source_relation(NutProof.RFIndexedLowMask.RFIndexedLowMask.requested 39).
End Sources.

Section Actual.
Context choices inputs initial current records
 (Execution:NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records).
Hypothesis Init:firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
Hypothesis Domain:NutProof.IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
Let dut:=NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current.
Let k:=NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current.
Theorem selected_saved_three_views middle_inputs middle_states reference_inputs reference_states
 (middle:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)middle_inputs middle_states)
 (reference:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+2)middle_states reference_inputs reference_states)owner:
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)middle_inputs false=Some middle_states ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store middle))=true ->Sources.source_relation(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state middle)) ->
 is_zero(Store.acc 32893%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->NutProof.IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.reference_clear(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference) ->
 if is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference))then
 NutProof.JALRNormalizedTargetArithmetic.JALRNormalizedTargetArithmetic.clear39(Store.acc 46586%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store middle))=low 39(Store.acc 9699%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state reference)))
 else Store.acc 9699%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state reference))=ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 move=>Slot EvalMiddle EvalReference Previous Active ReferenceClear.
 have Origin:=@NutProof.IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.actual_origin choices inputs initial current records Execution.
 have Unit:=@NutProof.IMCNoExceptionSelectedPCEXFU.IMCNoExceptionSelectedPCEXFU.selected_ex_fu choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner NutProof.IMPCArithmeticCapture.IMPCArithmeticCapture.OpJALR Slot Active.
 have[Valid _]:=ReferenceJALRInstructionFields.ReferenceJALRInstructionFields.active_instruction reference Active.
 have[Reset[Flush Consume]]:=@NutProof.IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.selected_gates choices current middle_inputs middle_states reference_inputs reference_states middle reference Valid.
 have CSRReset:is_zero(Store.acc 41544%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut))=true by rewrite(MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal dut).
 have TrapClear:=IMCNoExceptionTrapClear.IMCNoExceptionTrapClear.actual_trap_clear choices _ initial _ Init Domain current records Execution CSRReset.
 have Priority:=ALUNormalResolvedPriority.ALUNormalResolvedPriority.actual_priority dut Unit TrapClear.
 have[func Function]:=JALRRecordedFunctionModes.JALRRecordedFunctionModes.selected_three_view_function choices k(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)middle_inputs middle_states reference_inputs reference_states dut middle reference owner Origin Slot Unit Active.
 have[Left Right]:=NutProof.JALRThreeViewViewOperands.JALRThreeViewViewOperands.actual_three_view_operands(NutProof.RFIndexedLowMask.RFIndexedLowMask.requested 39)choices k(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)middle_inputs middle_states reference_inputs reference_states dut middle reference owner Origin EvalMiddle EvalReference Previous Slot Unit Active.
 have LowLeft:=NutProof.RFIndexedLowMask.RFIndexedLowMask.equality_low 39 _ _ (erefl true:39<=64)Left.
 have Target:Store.acc 41782%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)=low 39(LoFirrtl.addB_ext(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference))(Store.acc 23896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference))).
 { rewrite(JALRActualResolvedTarget.JALRActualResolvedTarget.actual_target dut func Function)Right.
   exact(BranchPCRFJointResolvedStep.BranchPCRFJointResolvedStep.add_low39 _ _ _ LowLeft). }
 have Next:=ReferenceJumpNoExceptionPC.ReferenceJumpNoExceptionPC.jalr_next reference Active ReferenceClear.
 case ReferenceReset:(is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference)))in Next|-*;last exact Next.
 rewrite(JumpRedirectTargetTransport.JumpRedirectTargetTransport.captured_target_to_ifu choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)middle_inputs middle_states dut middle)Consume Priority NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _(leqnn 39))Target !NutProof.JALRNormalizedTargetArithmetic.JALRNormalizedTargetArithmetic.clear39_low39.
 rewrite Next(low_low _(erefl true:39<=64))(ReferenceJALRClearedTarget.ReferenceJALRClearedTarget.actual_target reference)(JALRRawLowTargetCompatibility.JALRRawLowTargetCompatibility.cleared_extract _).
 exact(NutProof.JALRNormalizedTargetArithmetic.JALRNormalizedTargetArithmetic.clear39_low64 _).

Qed.
End Actual.

(* Exact SAME synchronized execution: no terminal-state equality between
   independently reconstructed histories and no caller FU or resolved-PC cut.
   RF and low-frontier are local simultaneous-induction hypotheses only. *)
Theorem owned_same_execution choices inputs initial current middle after records owner:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 NutProof.IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current middle ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)middle after ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices middle))1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices middle)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices middle) ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices middle)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->
 (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices middle)))=true ->Sources.source_relation(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices middle))) ->
 is_zero(Store.acc 32893%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false ->
 if is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))then
 NutProof.JALRNormalizedTargetArithmetic.JALRNormalizedTargetArithmetic.clear39(Store.acc 46586%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices middle)))=low 39(Store.acc 9699%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))))
 else Store.acc 9699%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 move=>Init Domain Past First Second EvalMiddle EvalAfter Slot Previous Active.
 have[wv[rv[WM RM]]]:=NutProof.IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.two_views choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current middle after First Second.
 have MW:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state wv=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices middle).
 { have L:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root wv. have U:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices middle). rewrite L in U. exact(Some_inj U). }
 have RW:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state rv=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after).
 { have L:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root rv. have U:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after). rewrite L in U. exact(Some_inj U). }
 have TC:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices middle=NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current).
 { destruct First;reflexivity. }
 have C1:=NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current middle First.
 have C2:=NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)middle after Second.
 have E1:firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices middle)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices middle).
 { rewrite -C1. exact EvalMiddle. }
 have E2:firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+2)1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices middle)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after).
 { rewrite -C1 -C2. exact EvalAfter. }
 have MiddlePast:=NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current middle records Past First EvalMiddle.
 have AfterPast:=NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)middle after _ MiddlePast Second EvalAfter.
 have Reached:=IMCNoExceptionActualPoint.IMCNoExceptionActualPoint.reached choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after _ AfterPast.
 have Clear:=NutProof.IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.reached_reference_clear choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))Domain Reached.
 have PP:is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store wv))=true ->Sources.source_relation(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store rv)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state wv).
 { rewrite WM RM MW. exact Previous. }
 have Result:=selected_saved_three_views choices inputs initial current records Past Init Domain(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices middle)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices middle)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)wv rv owner Slot E1 E2 PP ltac:(rewrite RM;exact Active)ltac:(rewrite RM;exact Clear).
 rewrite WM RM RW in Result. exact Result.
Qed.
Theorem actual_same_execution choices inputs initial current middle after records:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 NutProof.IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current middle ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)middle after ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices middle))1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices middle)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices middle) ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices middle)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices middle)))=true ->Sources.source_relation(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices middle))) ->
 is_zero(Store.acc 32893%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false ->
 if is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))then
 NutProof.JALRNormalizedTargetArithmetic.JALRNormalizedTargetArithmetic.clear39(Store.acc 46586%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices middle)))=low 39(Store.acc 9699%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))))
 else Store.acc 9699%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 move=>Init Domain Past First Second EvalMiddle EvalAfter Previous Active.
 have MiddlePast:=NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current middle records Past First EvalMiddle.
 have AfterPast:=NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)middle after _ MiddlePast Second EvalAfter.
 have Origin:=@NutProof.IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.actual_origin choices inputs initial after _ AfterPast.
 have History:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices after)Origin.
 have[_[_ Valid]]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)History _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)).
 have[RefValid _]:=ReferenceJALRInstructionFields.ReferenceJALRInstructionFields.active_instruction(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)Active.
 unfold NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.active in Valid. rewrite RefValid /= in Valid.
 case Checker:(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after))=>[owner|]in Valid;last discriminate Valid.
 have Owner:=Checker.
 rewrite(IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.checker_tokens choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)middle after Second)in Owner.
 case Reset:(is_zero(Store.acc 7922%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices middle))))in Owner;last discriminate Owner.
 rewrite(IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.wb_tokens choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current middle First)in Owner.
 case Gate:(is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))) && is_zero(Store.acc 8320%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))) && ~~is_zero(Store.acc 8256%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))))in Owner;last discriminate Owner.
 exact(owned_same_execution choices inputs initial current middle after records owner Init Domain Past First Second EvalMiddle EvalAfter Owner Previous Active).
Qed.
End IMCIJALRNormalizedSavedSuccessor.
