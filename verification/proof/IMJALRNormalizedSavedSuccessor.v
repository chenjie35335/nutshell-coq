From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMNoExceptionSelectedPCEXFU JALRThreeViewViewOperands JALRRecordedFunctionModes JALRActualResolvedTarget RFIndexedLowMask BranchPCRFJointResolvedStep ReferenceJALRClearedTarget JALRNormalizedTargetArithmetic JALRRawLowTargetCompatibility ReferenceJumpNoExceptionPC IMNoExceptionPCControl ALUNormalResolvedPriority JumpRedirectTargetTransport IMStrictLinkedCheckerWindow EXTokenHistoryValidity.
Module IMJALRNormalizedSavedSuccessor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module O:=IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.
Module FU:=IMNoExceptionSelectedPCEXFU.IMNoExceptionSelectedPCEXFU.
Module I:=IMPCArithmeticCapture.IMPCArithmeticCapture.
Module Math:=JALRNormalizedTargetArithmetic.JALRNormalizedTargetArithmetic.
Module W:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module X:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module LowMask:=RFIndexedLowMask.RFIndexedLowMask.
Module Read:=JALRThreeViewViewOperands.JALRThreeViewViewOperands.
Module Sources.
Definition source_relation:=Read.source_relation(LowMask.requested 39).
End Sources.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Section Actual.
Context choices inputs initial current records
 (Execution:S.execution choices initial(Prefix.samples inputs)current records).
Hypothesis Init:R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
 (head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial.
Hypothesis Domain:D.domain choices initial(Prefix.samples inputs).
Let dut:=P.actual choices current.
Let k:=P.cycle choices current.
Theorem selected_saved_three_views middle_inputs middle_states reference_inputs reference_states
 (middle:V.edge_view choices(F.Cycle k.+1)(P.states choices current)middle_inputs middle_states)
 (reference:V.edge_view choices(F.Cycle k.+2)middle_states reference_inputs reference_states)owner:
 T.ex_token(P.tokens choices current)=Some owner ->
 R.eval_module choices(F.Cycle k.+1)1[::lo_module_0]0%num[::](P.states choices current)middle_inputs false=Some middle_states ->
 R.eval_module choices(F.Cycle k.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 (is_zero(Store.acc 1297%num(A.lane_store middle))=true ->Sources.source_relation(A.lane_store reference)(V.view_state middle)) ->
 is_zero(Store.acc 32893%num(A.lane_store reference))=false ->D.reference_clear(A.lane_store reference) ->
 if is_zero(Store.acc 8902%num(A.lane_store reference))then
 Math.clear39(Store.acc 46586%num(A.lane_store middle))=low 39(Store.acc 9699%num(C.next_registers(V.view_state reference)))
 else Store.acc 9699%num(C.next_registers(V.view_state reference))=ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 move=>Slot EvalMiddle EvalReference Previous Active ReferenceClear.
 have Origin:=@O.actual_origin choices inputs initial current records Execution.
 have Unit:=@FU.selected_ex_fu choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner I.OpJALR Slot Active.
 have[Valid _]:=ReferenceJALRInstructionFields.ReferenceJALRInstructionFields.active_instruction reference Active.
 have[Reset[Flush Consume]]:=@O.selected_gates choices current middle_inputs middle_states reference_inputs reference_states middle reference Valid.
 have Trap:=IMNoExceptionPCControl.IMNoExceptionPCControl.actual_dut_raise_clear choices _ initial _ Init Domain current records Execution Reset.
 have TrapClear:is_zero(Store.acc 42680%num(A.lane_store dut))=true by rewrite Trap.
 have Priority:=ALUNormalResolvedPriority.ALUNormalResolvedPriority.actual_priority dut Unit TrapClear.
 have[func Function]:=JALRRecordedFunctionModes.JALRRecordedFunctionModes.selected_three_view_function choices k(P.states choices current)(P.tokens choices current)(P.stores choices current)(P.previous choices current)(P.inputs choices current)middle_inputs middle_states reference_inputs reference_states dut middle reference owner Origin Slot Unit Active.
 have[Left Right]:=Read.actual_three_view_operands(LowMask.requested 39)choices k(P.states choices current)(P.tokens choices current)(P.stores choices current)(P.previous choices current)(P.inputs choices current)middle_inputs middle_states reference_inputs reference_states dut middle reference owner Origin EvalMiddle EvalReference Previous Slot Unit Active.
 have LowLeft:=LowMask.equality_low 39 _ _ (erefl true:39<=64)Left.
 have Target:Store.acc 41782%num(A.lane_store dut)=low 39(LoFirrtl.addB_ext(Store.acc 20102%num(A.lane_store reference))(Store.acc 23896%num(A.lane_store reference))).
 { rewrite(JALRActualResolvedTarget.JALRActualResolvedTarget.actual_target dut func Function)Right.
   exact(BranchPCRFJointResolvedStep.BranchPCRFJointResolvedStep.add_low39 _ _ _ LowLeft). }
 have Next:=ReferenceJumpNoExceptionPC.ReferenceJumpNoExceptionPC.jalr_next reference Active ReferenceClear.
 case ReferenceReset:(is_zero(Store.acc 8902%num(A.lane_store reference)))in Next|-*;last exact Next.
 rewrite(JumpRedirectTargetTransport.JumpRedirectTargetTransport.captured_target_to_ifu choices(F.Cycle k)(F.Cycle k.+1)(P.previous choices current)(P.inputs choices current)(P.states choices current)middle_inputs middle_states dut middle)Consume Priority X.fit_uint_low(low_low _(leqnn 39))Target !Math.clear39_low39.
 rewrite Next(low_low _(erefl true:39<=64))(ReferenceJALRClearedTarget.ReferenceJALRClearedTarget.actual_target reference)(JALRRawLowTargetCompatibility.JALRRawLowTargetCompatibility.cleared_extract _).
 exact(Math.clear39_low64 _).

Qed.
End Actual.

(* Exact SAME synchronized execution: no terminal-state equality between
   independently reconstructed histories and no caller FU or resolved-PC cut.
   RF and low-frontier are local simultaneous-induction hypotheses only. *)
Theorem owned_same_execution choices inputs initial current middle after records owner:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
 (head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->
 S.execution choices initial(Prefix.samples inputs)current records ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)current middle ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)middle after ->
 R.eval_module choices(F.Cycle(P.cycle choices middle))1[::lo_module_0]0%num[::](P.states choices current)(P.inputs choices middle)false=Some(P.states choices middle) ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices middle)(P.inputs choices after)false=Some(P.states choices after) ->
 T.ex_token(P.tokens choices current)=Some owner ->
 (is_zero(Store.acc 1297%num(A.lane_store(P.actual choices middle)))=true ->Sources.source_relation(A.lane_store(P.actual choices after))(V.view_state(P.actual choices middle))) ->
 is_zero(Store.acc 32893%num(A.lane_store(P.actual choices after)))=false ->
 if is_zero(Store.acc 8902%num(A.lane_store(P.actual choices after)))then
 Math.clear39(Store.acc 46586%num(A.lane_store(P.actual choices middle)))=low 39(Store.acc 9699%num(C.next_registers(V.view_state(P.actual choices after))))
 else Store.acc 9699%num(C.next_registers(V.view_state(P.actual choices after)))=ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 move=>Init Domain Past First Second EvalMiddle EvalAfter Slot Previous Active.
 have[wv[rv[WM RM]]]:=W.two_views choices initial(Prefix.samples inputs)current middle after First Second.
 have MW:V.view_state wv=V.view_state(P.actual choices middle).
 { have L:=V.view_root wv. have U:=V.view_root(P.actual choices middle). rewrite L in U. exact(Some_inj U). }
 have RW:V.view_state rv=V.view_state(P.actual choices after).
 { have L:=V.view_root rv. have U:=V.view_root(P.actual choices after). rewrite L in U. exact(Some_inj U). }
 have TC:P.tokens choices middle=T.advance_tokens(P.cycle choices current)(A.lane_store(P.actual choices current))(P.tokens choices current).
 { destruct First;reflexivity. }
 have C1:=PF.link_cycle Q.LoadQueue choices initial(Prefix.samples inputs)current middle First.
 have C2:=PF.link_cycle Q.LoadQueue choices initial(Prefix.samples inputs)middle after Second.
 have E1:R.eval_module choices(F.Cycle(P.cycle choices current).+1)1[::lo_module_0]0%num[::](P.states choices current)(P.inputs choices middle)false=Some(P.states choices middle).
 { rewrite -C1. exact EvalMiddle. }
 have E2:R.eval_module choices(F.Cycle(P.cycle choices current).+2)1[::lo_module_0]0%num[::](P.states choices middle)(P.inputs choices after)false=Some(P.states choices after).
 { rewrite -C1 -C2. exact EvalAfter. }
 have MiddlePast:=S.next choices initial(Prefix.samples inputs)current middle records Past First EvalMiddle.
 have AfterPast:=S.next choices initial(Prefix.samples inputs)middle after _ MiddlePast Second EvalAfter.
 have Reached:=IMNoExceptionActualPoint.IMNoExceptionActualPoint.reached choices initial(Prefix.samples inputs)after _ AfterPast.
 have Clear:=D.reached_reference_clear choices initial(Prefix.samples inputs)(P.cycle choices after)(A.lane_store(P.actual choices after))Domain Reached.
 have PP:is_zero(Store.acc 1297%num(A.lane_store wv))=true ->Sources.source_relation(A.lane_store rv)(V.view_state wv).
 { rewrite WM RM MW. exact Previous. }
 have Result:=selected_saved_three_views choices inputs initial current records Past Init Domain(P.inputs choices middle)(P.states choices middle)(P.inputs choices after)(P.states choices after)wv rv owner Slot E1 E2 PP ltac:(rewrite RM;exact Active)ltac:(rewrite RM;exact Clear).
 rewrite WM RM RW in Result. exact Result.
Qed.
Theorem actual_same_execution choices inputs initial current middle after records:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
 (head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->
 S.execution choices initial(Prefix.samples inputs)current records ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)current middle ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)middle after ->
 R.eval_module choices(F.Cycle(P.cycle choices middle))1[::lo_module_0]0%num[::](P.states choices current)(P.inputs choices middle)false=Some(P.states choices middle) ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices middle)(P.inputs choices after)false=Some(P.states choices after) ->
 (is_zero(Store.acc 1297%num(A.lane_store(P.actual choices middle)))=true ->Sources.source_relation(A.lane_store(P.actual choices after))(V.view_state(P.actual choices middle))) ->
 is_zero(Store.acc 32893%num(A.lane_store(P.actual choices after)))=false ->
 if is_zero(Store.acc 8902%num(A.lane_store(P.actual choices after)))then
 Math.clear39(Store.acc 46586%num(A.lane_store(P.actual choices middle)))=low 39(Store.acc 9699%num(C.next_registers(V.view_state(P.actual choices after))))
 else Store.acc 9699%num(C.next_registers(V.view_state(P.actual choices after)))=ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 move=>Init Domain Past First Second EvalMiddle EvalAfter Previous Active.
 have MiddlePast:=S.next choices initial(Prefix.samples inputs)current middle records Past First EvalMiddle.
 have AfterPast:=S.next choices initial(Prefix.samples inputs)middle after _ MiddlePast Second EvalAfter.
 have Origin:=@O.actual_origin choices inputs initial after _ AfterPast.
 have History:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices(P.cycle choices after)(P.states choices after)(P.tokens choices after)(P.stores choices after)Origin.
 have[_[_ Valid]]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices(P.cycle choices after)(P.states choices after)(P.tokens choices after)History _ (V.view_root(P.actual choices after)).
 have[RefValid _]:=ReferenceJALRInstructionFields.ReferenceJALRInstructionFields.active_instruction(P.actual choices after)Active.
 unfold T.active in Valid. rewrite RefValid /= in Valid.
 case Checker:(T.checker_token(P.tokens choices after))=>[owner|]in Valid;last discriminate Valid.
 have Owner:=Checker.
 rewrite(IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.checker_tokens choices initial(Prefix.samples inputs)middle after Second)in Owner.
 case Reset:(is_zero(Store.acc 7922%num(A.lane_store(P.actual choices middle))))in Owner;last discriminate Owner.
 rewrite(IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.wb_tokens choices initial(Prefix.samples inputs)current middle First)in Owner.
 case Gate:(is_zero(Store.acc 1297%num(A.lane_store(P.actual choices current))) && is_zero(Store.acc 8320%num(A.lane_store(P.actual choices current))) && ~~is_zero(Store.acc 8256%num(A.lane_store(P.actual choices current))))in Owner;last discriminate Owner.
 exact(owned_same_execution choices inputs initial current middle after records owner Init Domain Past First Second EvalMiddle EvalAfter Owner Previous Active).
Qed.
Print Assumptions actual_same_execution.
End IMJALRNormalizedSavedSuccessor.
