From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require FenceRFPhaseHold WBRecordedNoWrite DUTFenceNoWriteEnable EXMemoryCheckerIssueWord EXMemoryReportJointWitness EXFunctionHistoryRaw PipelineResetCoherence ReferenceInstructionNormalization EXTokenHistoryValidity.
From NutProof Require Import ActualRegisterLane ParameterizedRFTransitionCone.
Module FenceOwnerRFPhaseHold.
Lemma ordinary_not_default n:
 (n = 0 \/ n = 19) ->~FenceInstruction.FenceInstruction.ordinary_fence_pattern(from_nat 32 n).
Proof.
 move=>[->|->][code[Bound Pattern]].
 all: destruct code as[|code];try discriminate Bound;vm_compute in Pattern;discriminate Pattern.
Qed.
Theorem ordinary_decodes_raw {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 FenceInstruction.FenceInstruction.ordinary_fence_pattern(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Pattern. have Decode:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode view.
 change(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=if is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 32 else if ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(ActualRegisterLane.ActualRegisterLane.lane_store view)then from_nat 32 19 else Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))in Decode.
 case Checker:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Decode.
 - exfalso. apply(ordinary_not_default 0(or_introl(erefl _))). rewrite Decode in Pattern. exact Pattern.
 - split;first exact Checker.
   case Blocked:(ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(ActualRegisterLane.ActualRegisterLane.lane_store view))in Decode;last exact Decode.
   exfalso. apply(ordinary_not_default 19(or_intror(erefl _))). rewrite Decode in Pattern. exact Pattern.
Qed.
Theorem surviving_checker_fence_controls choices k older i0 s0 i1 s1 tokens stores
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 FenceInstruction.FenceInstruction.ordinary_fence_pattern(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store after)) ->
 exists issue,EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=Some owner /\stores owner=Some issue /\
 FenceInstruction.FenceInstruction.ordinary_fence_pattern(Store.acc 8378%num issue) /\
 is_zero(Store.acc 8144%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true /\
 Store.acc 8029%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false].
Proof.
 move=>History Evaluate Slot Pattern. have SavedSlot:=Slot.
 cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens]in Slot.
 case Reset:(is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store before)))in Slot;last discriminate Slot.
 have WB:EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=Some owner by exact Slot.
 have[PhysReset WBReset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0 before.
 have PhysicalReset:is_zero(Store.acc 8144%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true.
 { rewrite PhysReset -WBReset. exact Reset. }
 have Next:=EXFunctionHistory.EXFunctionHistory.origin_next choices k older i0 s0 i1 s1 tokens stores before after History Evaluate.
 have[issue[At Word]]:=EXMemoryCheckerIssueWord.EXMemoryCheckerIssueWord.actual_checker_issue_word choices k.+1 s1(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)(EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store before)stores)(ActualFlatEdgeView.ActualFlatEdgeView.view_state after)owner Next(ActualFlatEdgeView.ActualFlatEdgeView.view_root after)SavedSlot.
 have[_ Decoded]:=ordinary_decodes_raw after Pattern.
 have IssuePattern:FenceInstruction.FenceInstruction.ordinary_fence_pattern(Store.acc 8378%num issue).
 { destruct Pattern as[code[Bound Mask]]. exists code. split;first exact Bound.
   unfold FenceInstruction.FenceInstruction.fence_pattern in Mask |- *.
   change(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=low 32(Store.acc 8378%num issue))in Word.
   rewrite Decoded Word(low_low _ (erefl true:32<=32))in Mask. exact Mask. }
 have[last[_[_[BoundWB Rest]]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices k s0 tokens(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k s0 tokens stores History).
 rewrite(EXFunctionHistory.EXFunctionHistory.record_issue_old k(ActualRegisterLane.ActualRegisterLane.lane_store before)stores(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens)owner BoundWB WB)in At.
 have Raw:=DUTFenceNoWriteEnable.DUTFenceNoWriteEnable.recorded_fence_no_write choices k s0 tokens stores History owner issue At IssuePattern.
 have NoWrite:=WBRecordedNoWrite.WBRecordedNoWrite.same_history_wb_no_write choices k s0 tokens stores History older i0 before owner issue WB At Raw.
 exists issue. exact(conj WB(conj At(conj IssuePattern(conj PhysicalReset NoWrite)))).
Qed.
Theorem fence_owner_phase_hold choices k older i0 s0 i1 s1 tokens stores
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=true ->
 FenceInstruction.FenceInstruction.ordinary_fence_pattern(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store after)) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state after).
Proof.
 move=>History Evaluate Slot RefReset Pattern Prior.
 have[issue[WB[At[Ordinary[Reset NoWrite]]]]]:=surviving_checker_fence_controls choices k older i0 s0 i1 s1 tokens stores before after owner History Evaluate Slot Pattern.
 exact(FenceRFPhaseHold.FenceRFPhaseHold.fence_phase_hold choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 before after Reset NoWrite RefReset Pattern Prior).
Qed.
End FenceOwnerRFPhaseHold.
