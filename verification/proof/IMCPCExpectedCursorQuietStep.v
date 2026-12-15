From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMStrictCheckerOwnerWindow IMStrictLinkedCheckerWindow ActualFlatEdgeView ActualReferenceReset ActualRegisterLane EXFunctionHistoryRaw EXMemoryPendingFlowExecution EXMemoryReportExecutionAncestor EXMemoryRequestPipelineOwner EXMemoryRequestPipelineTrace EXTokenHistoryValidity EXWBCheckerTokenStep IMCPCExpectedCursorLedger IMWeakPCFrontier LoadSynchronizedReceiptExecution MemoryQueueControlEdge ReferenceArchitecturalPCStep ReferencePCExactNextPriority.

Module IMCPCExpectedCursorQuietStep.
Lemma reset_representation:low 39 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reset_pc=low 39 ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof. vm_compute;reflexivity. Qed.
Theorem actual_reset choices(before after:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)expected last:
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reset_obligation choices before after expected last.
Proof.
 unfold IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reset_obligation. move=>Reset.
 rewrite(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reset_override choices before after expected last Reset)/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reference_match /=.
 rewrite(ReferencePCExactNextPriority.ReferencePCExactNextPriority.actual_next_priority(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))
  (ActualReferenceReset.ActualReferenceReset.reference_reset_equal(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))Reset.
 exact reset_representation.
Qed.
Lemma checker_empty_valid_zero choices initial whole current records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=None ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true.
Proof.
 move=>Past Empty.
 have Actual:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.actual_execution choices initial whole current records Past.
 have Trace:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Actual.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ Trace.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Tokens:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)Origin.
 have[_[_ Valid]]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)Tokens _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
 rewrite Empty /EXWBCheckerTokenStep.EXWBCheckerTokenStep.active /= in Valid.
 by case Zero:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))))in Valid.
Qed.
(* Neither exception candidates in bubbles nor future instruction/metadata
   values are restricted: actual checker emptiness selects the real hold. *)
Theorem actual_bubble choices initial whole before after records expected last:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.bubble_obligation choices before after expected last.
Proof.
 move=>Past Link Eval. unfold IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.bubble_obligation. move=>Previous Reset Empty.
 have Future:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial whole before after records Past Link Eval.
 have Checker:EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)=None.
 { rewrite(IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.checker_tokens choices initial whole before after Link). exact Empty. }
 have Valid:=checker_empty_valid_zero choices initial whole after _ Future Checker.
 have RefReset:is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true.
 { rewrite(ActualReferenceReset.ActualReferenceReset.reference_reset_equal(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)). exact Reset. }
 have Next:Store.acc 9699%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=Store.acc 14718%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)).
 { by rewrite(ReferencePCExactNextPriority.ReferencePCExactNextPriority.actual_next_priority(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))RefReset Valid. }
 have[rv[Store State]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view choices initial whole before after Link.
 have Carry:=IMWeakPCFrontier.IMWeakPCFrontier.reference_carry choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before))(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before).+1)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)rv.
 rewrite(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.bubble_hold choices before after expected last Reset Empty)/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reference_match /= Next -Store Carry(low_low _(erefl true:39<=64)).
 exact Previous.
Qed.
End IMCPCExpectedCursorQuietStep.
