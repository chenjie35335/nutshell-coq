From NutProof Require IMCNoExceptionActualPoint.
From NutProof Require FrontendIMCLegalInstructionDomain.
From NutProof Require IMCExceptionOrdinaryLink IMCExceptionOrdinarySelectedControlEXFU.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CBRecordedOperands CBranchSourceFields ReferenceCBNextPC CBThreeViewResolvedTarget IMWeakPCFrontier CBThreeViewResolvedTarget ReferenceCJumpArithmetic ReferenceCJumpNextPC ReferenceCJImmediate ALUNormalResolvedPriority JumpRedirectTargetTransport IMStrictLinkedCheckerWindow EXTokenHistoryValidity BranchPCRFJointResolvedStep.
Module IMCExceptionOrdinaryCBranchSavedSuccessor.

Section Actual.
Context choices inputs initial current records
 (Execution:LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records).
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
Hypothesis Domain:(FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) /\ is_zero(Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true).
Let dut:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current.
Let k:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current.
Theorem selected_saved_three_views middle_inputs middle_states reference_inputs reference_states
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)middle_states reference_inputs reference_states)owner op:
 CBranchSourceFields.CBranchSourceFields.branch_op op ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)middle_inputs false=Some middle_states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store middle))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state middle)) ->
 IMWeakPCFrontier.IMWeakPCFrontier.low_frontier middle(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store dut)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)) ->
 is_zero(Store.acc (IMCCControlCapture.IMCCControlCapture.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->(is_zero(Store.acc 8902%num (ActualRegisterLane.ActualRegisterLane.lane_store reference))=true ->is_zero(Store.acc 9772%num (ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->is_zero(Store.acc 14810%num (ActualRegisterLane.ActualRegisterLane.lane_store reference))=true) ->
 if is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))then
 Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store middle)=low 39(Store.acc 9699%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state reference)))
 else Store.acc 9699%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state reference))=ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 move=>Cases Slot EvalMiddle EvalReference Previous Frontier Active ReferenceClear.
 have Origin:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.actual_origin choices inputs initial current records Execution.
 have Unit:=@IMCExceptionOrdinarySelectedControlEXFU.IMCExceptionOrdinarySelectedControlEXFU.selected_ex_fu choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner op Slot Active.
 have[Valid _]:=CControlReferencePatterns.CControlReferencePatterns.active_instruction reference op Active.
 have[Reset[Flush Consume]]:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.selected_gates choices current middle_inputs middle_states reference_inputs reference_states middle reference Valid.
 have CSRReset:is_zero(Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))=true.
 { rewrite(MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal dut). exact Reset. }
 have TrapClear:=proj2 Domain.
 have Priority:=ALUNormalResolvedPriority.ALUNormalResolvedPriority.actual_priority dut Unit TrapClear.
 have Target:=CBThreeViewResolvedTarget.CBThreeViewResolvedTarget.actual_target choices k(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)middle_inputs middle_states reference_inputs reference_states dut middle reference owner op Cases Origin EvalMiddle EvalReference Previous Slot Unit Active.
 have FlushWB:is_zero(Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))=true.
 { rewrite -(proj1(MscratchPhaseControl.MscratchPhaseControl.csr_flush_equal_and_width dut)). exact Flush. }
 have WB:EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store dut)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current))=Some owner.
 { cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]. by rewrite Reset FlushWB Consume Slot. }
 have Match:=Frontier owner WB.
 rewrite(PCPipelineObservation.PCPipelineObservation.ex_pc_to_wb_two_views choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)middle_inputs middle_states dut middle Consume)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _(leqnn 39))in Match.
 have Carry:=IMWeakPCFrontier.IMWeakPCFrontier.reference_carry choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)(LoFormalExpr.LoFormalExpr.Cycle k.+2)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)middle_inputs middle_states reference_inputs reference_states middle reference.
 have PCMatch:low 39(Store.acc 7676%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))=low 39(Store.acc 14718%num(ActualRegisterLane.ActualRegisterLane.lane_store reference)).
 { rewrite Carry(low_low _(erefl true:39<=64)). exact Match. }
 have RefActive:is_zero(Store.acc(ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.guard(CBRecordedOperands.CBRecordedOperands.refop op))(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false.
 { destruct Cases as[Case|Case];subst op;exact Active. }
 have Next:=ReferenceCBNextPC.ReferenceCBNextPC.actual_next reference(CBRecordedOperands.CBRecordedOperands.refop op)RefActive ReferenceClear.
 have Imm:=ReferenceCBImmediate.ReferenceCBImmediate.actual_immediate reference(CBRecordedOperands.CBRecordedOperands.refop op)RefActive.
 have PCOperand:low 39(Store.acc 41614%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))=low 39(Store.acc 14718%num(ActualRegisterLane.ActualRegisterLane.lane_store reference)).
 { rewrite(BranchALUInputSources.BranchALUInputSources.pc dut)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (leqnn 39)). exact PCMatch. }
 case ReferenceReset:(is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store reference)))in Next|-*;last exact Next.
 rewrite(JumpRedirectTargetTransport.JumpRedirectTargetTransport.captured_target_to_ifu choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)middle_inputs middle_states dut middle)Consume Priority ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _(leqnn 39))Target Next Imm.
 case:(ReferenceCBDecision.ReferenceCBDecision.taken(CBRecordedOperands.CBRecordedOperands.refop op)(ReferenceCBDecision.ReferenceCBDecision.register_value reference));rewrite !(low_low _ (leqnn 39))(low_low _ (erefl true:39<=64)).
 - exact(BranchPCRFJointResolvedStep.BranchPCRFJointResolvedStep.add_low39 _ _ _ PCOperand).
 - apply to_Zpos_inj_ss;first by rewrite !size_low.
   rewrite -!to_Zpos_mod_pow2 !LoFirrtl.to_Zpos_addB_ext.
   have MatchZ:=f_equal to_Zpos PCOperand. rewrite -!to_Zpos_mod_pow2 in MatchZ.
   rewrite(Z.add_mod(to_Zpos(Store.acc 41614%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)))(to_Zpos(from_nat 2 2))(2^39)%Z ltac:(discriminate))
   (Z.add_mod(to_Zpos(Store.acc 14718%num(ActualRegisterLane.ActualRegisterLane.lane_store reference)))(to_Zpos(from_nat 3 2))(2^39)%Z ltac:(discriminate)) MatchZ. reflexivity.
Qed.
End Actual.
(* Exact SAME synchronized execution: no terminal-state equality between
   independently reconstructed histories and no caller FU or resolved-PC cut.
   RF and low-frontier are local simultaneous-induction hypotheses only. *)
Theorem owned_same_execution choices inputs initial current middle after records owner op:
 CBranchSourceFields.CBranchSourceFields.branch_op op ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 ((FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) /\ is_zero(Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true) /\ (is_zero(Store.acc 8902%num (ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->is_zero(Store.acc 9772%num (ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false ->is_zero(Store.acc 14810%num (ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true)) ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current middle ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)middle after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices middle))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices middle)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices middle) ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices middle)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices middle)))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices middle))) ->
 IMWeakPCFrontier.IMWeakPCFrontier.low_frontier(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices middle)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices middle) ->
 is_zero(Store.acc (IMCCControlCapture.IMCCControlCapture.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false ->
 if is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))then
 Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices middle))=low 39(Store.acc 9699%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))))
 else Store.acc 9699%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 move=>Cases Init Domain Past First Second EvalMiddle EvalAfter Slot Previous Frontier Active.
 have[wv[rv[WM RM]]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.two_views choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current middle after First Second.
 have MW:ActualFlatEdgeView.ActualFlatEdgeView.view_state wv=ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices middle).
 { have L:=ActualFlatEdgeView.ActualFlatEdgeView.view_root wv. have U:=ActualFlatEdgeView.ActualFlatEdgeView.view_root(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices middle). rewrite L in U. exact(Some_inj U). }
 have RW:ActualFlatEdgeView.ActualFlatEdgeView.view_state rv=ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after).
 { have L:=ActualFlatEdgeView.ActualFlatEdgeView.view_root rv. have U:=ActualFlatEdgeView.ActualFlatEdgeView.view_root(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after). rewrite L in U. exact(Some_inj U). }
 have TC:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices middle=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current).
 { destruct First;reflexivity. }
 have C1:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current middle First.
 have C2:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)middle after Second.
 have E1:LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices middle)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices middle).
 { rewrite -C1. exact EvalMiddle. }
 have E2:LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+2)1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices middle)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after).
 { rewrite -C1 -C2. exact EvalAfter. }
 have MiddlePast:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current middle records Past First EvalMiddle.
 have AfterPast:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)middle after _ MiddlePast Second EvalAfter.
 have Reached:=IMCNoExceptionActualPoint.IMCNoExceptionActualPoint.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after _ AfterPast.
 have Clear:=proj2 Domain.
 have FF:IMWeakPCFrontier.IMWeakPCFrontier.low_frontier wv(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)).
 { unfold IMWeakPCFrontier.IMWeakPCFrontier.low_frontier in Frontier|-*. rewrite WM MW -TC. exact Frontier. }
 have RFMatch:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store wv))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state wv).
 { rewrite WM MW. exact Previous. }
 have Result:=selected_saved_three_views choices inputs initial current records Past Init (proj1 Domain)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices middle)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices middle)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)wv rv owner op Cases Slot E1 E2 RFMatch FF ltac:(rewrite RM;exact Active)ltac:(rewrite RM;exact Clear).
 rewrite WM RM RW in Result. exact Result.
Qed.
Theorem actual_same_execution choices inputs initial current middle after records op:
 CBranchSourceFields.CBranchSourceFields.branch_op op ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) middle after ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current middle ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)middle after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices middle))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices middle)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices middle) ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices middle)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices middle)))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices middle))) ->
 IMWeakPCFrontier.IMWeakPCFrontier.low_frontier(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices middle)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices middle) ->
 is_zero(Store.acc (IMCCControlCapture.IMCCControlCapture.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false ->
 if is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))then
 Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices middle))=low 39(Store.acc 9699%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))))
 else Store.acc 9699%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 move=>Cases Init Domain Past First Second EvalMiddle EvalAfter Previous Frontier Active.
 have MiddlePast:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current middle records Past First EvalMiddle.
 have AfterPast:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)middle after _ MiddlePast Second EvalAfter.
 have Origin:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.actual_origin choices inputs initial after _ AfterPast.
 have History:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices after)Origin.
 have[_[_ Valid]]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)History _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)).
 have[RefValid _]:=CControlReferencePatterns.CControlReferencePatterns.active_instruction(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)op Active.
 unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.active in Valid. rewrite RefValid /= in Valid.
 case Checker:(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after))=>[owner|]in Valid;last discriminate Valid.
 have Owner:=Checker.
 rewrite(IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.checker_tokens choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)middle after Second)in Owner.
 case Reset:(is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices middle))))in Owner;last discriminate Owner.
 rewrite(IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.wb_tokens choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current middle First)in Owner.
 case Gate:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))) && is_zero(Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))) && ~~is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))))in Owner;last discriminate Owner.
 have SlotEX:=IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.recover choices initial _ current middle after owner Domain First Second Checker.
 exact(owned_same_execution choices inputs initial current middle after records owner op Cases Init (conj SlotEX (proj2 (proj2 Domain))) Past First Second EvalMiddle EvalAfter Owner Previous Frontier Active).
Qed.
Print Assumptions selected_saved_three_views.
Print Assumptions actual_same_execution.
End IMCExceptionOrdinaryCBranchSavedSuccessor.
