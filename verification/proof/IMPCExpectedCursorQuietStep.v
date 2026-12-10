From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCExpectedCursorLedger IMStrictLinkedCheckerWindow EXTokenHistoryValidity EXFunctionHistoryRaw EXMemoryRequestPipelineOwner ActualReferenceReset ReferencePCExactNextPriority IMWeakPCFrontier.
Module IMPCExpectedCursorQuietStep.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module H:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.
Module EF:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module W:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.
Lemma reset_representation:low 39 E.reset_pc=low 39 ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof. vm_compute;reflexivity. Qed.
Theorem actual_reset choices(before after:P.point choices)expected last:
 E.reset_obligation choices before after expected last.
Proof.
 unfold E.reset_obligation. move=>Reset.
 rewrite(E.reset_override choices before after expected last Reset)/E.reference_match /=.
 rewrite(ReferencePCExactNextPriority.ReferencePCExactNextPriority.actual_next_priority(P.actual choices after))
  (ActualReferenceReset.ActualReferenceReset.reference_reset_equal(P.actual choices after))Reset.
 exact reset_representation.
Qed.
Lemma checker_empty_valid_zero choices initial whole current records:
 S.execution choices initial whole current records ->T.checker_token(P.tokens choices current)=None ->
 is_zero(Store.acc 9772%num(A.lane_store(P.actual choices current)))=true.
Proof.
 move=>Past Empty.
 have Actual:=S.actual_execution choices initial whole current records Past.
 have Trace:=EF.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Actual.
 have Pipeline:=H.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ Trace.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Tokens:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)Origin.
 have[_[_ Valid]]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)Tokens _ (V.view_root(P.actual choices current)).
 rewrite Empty /T.active /= in Valid.
 by case Zero:(is_zero(Store.acc 9772%num(A.lane_store(P.actual choices current))))in Valid.
Qed.
(* Neither exception candidates in bubbles nor future instruction/metadata
   values are restricted: actual checker emptiness selects the real hold. *)
Theorem actual_bubble choices initial whole before after records expected last:
 S.execution choices initial whole before records ->
 P.link Q.LoadQueue choices initial whole before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 E.bubble_obligation choices before after expected last.
Proof.
 move=>Past Link Eval. unfold E.bubble_obligation. move=>Previous Reset Empty.
 have Future:=S.next choices initial whole before after records Past Link Eval.
 have Checker:T.checker_token(P.tokens choices after)=None.
 { rewrite(IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.checker_tokens choices initial whole before after Link). exact Empty. }
 have Valid:=checker_empty_valid_zero choices initial whole after _ Future Checker.
 have RefReset:is_zero(Store.acc 8902%num(A.lane_store(P.actual choices after)))=true.
 { rewrite(ActualReferenceReset.ActualReferenceReset.reference_reset_equal(P.actual choices after)). exact Reset. }
 have Next:Store.acc 9699%num(C.next_registers(V.view_state(P.actual choices after)))=Store.acc 14718%num(A.lane_store(P.actual choices after)).
 { by rewrite(ReferencePCExactNextPriority.ReferencePCExactNextPriority.actual_next_priority(P.actual choices after))RefReset Valid. }
 have[rv[Store State]]:=W.next_view choices initial whole before after Link.
 have Carry:=IMWeakPCFrontier.IMWeakPCFrontier.reference_carry choices(F.Cycle(P.cycle choices before))(F.Cycle(P.cycle choices before).+1)(P.previous choices before)(P.inputs choices before)(P.states choices before)(P.inputs choices after)(P.states choices after)(P.actual choices before)rv.
 rewrite(E.bubble_hold choices before after expected last Reset Empty)/E.reference_match /= Next -Store Carry(low_low _(erefl true:39<=64)).
 exact Previous.
Qed.
Print Assumptions actual_reset.
Print Assumptions actual_bubble.
End IMPCExpectedCursorQuietStep.
