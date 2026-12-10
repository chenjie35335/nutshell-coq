From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require MemoryStoreRFPhaseHold WBRecordedNoWrite DUTMemoryStoreNoWriteEnable EXMemoryCheckerIssueWord EXMemoryReportJointWitness EXFunctionHistoryRaw PipelineResetCoherence ReferenceInstructionNormalization EXTokenHistoryValidity.
Module MemoryStoreOwnerRFPhaseHold.
Lemma ordinary_not_default n:
 (n = 0 \/ n = 19) ->~MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(from_nat 32 n).
Proof.
 move=>[->|->][code[Bound Pattern]].
 all: destruct code as[|[|[|[|code]]]];try discriminate Bound;vm_compute in Pattern;discriminate Pattern.
Qed.
Theorem ordinary_decodes_raw {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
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
Theorem surviving_checker_store_controls choices k older i0 s0 i1 s1 tokens stores
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store after)) ->
 exists issue,EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=Some owner /\stores owner=Some issue /\
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 8378%num issue) /\
 is_zero(Store.acc 8144%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true /\
 Store.acc 8029%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false].
Proof.
 move=>History Evaluate Slot Pattern. have SavedSlot:=Slot.
 cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens]in Slot.
 case Reset:(is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store before)))in Slot;last discriminate Slot.
 have WB:EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=Some owner by exact Slot.
 have[PhysReset WBReset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices _ _ _ _ before.
 have PhysicalReset:is_zero(Store.acc 8144%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true.
 { rewrite PhysReset -WBReset. exact Reset. }
 have Next:=EXFunctionHistory.EXFunctionHistory.origin_next choices k older i0 s0 i1 s1 tokens stores before after History Evaluate.
 have[issue[At Word]]:=EXMemoryCheckerIssueWord.EXMemoryCheckerIssueWord.actual_checker_issue_word choices k.+1 s1 _ _(ActualFlatEdgeView.ActualFlatEdgeView.view_state after)owner Next(ActualFlatEdgeView.ActualFlatEdgeView.view_root after)SavedSlot.
 have[_ Decoded]:=ordinary_decodes_raw after Pattern.
 have IssuePattern:MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 8378%num issue).
 { destruct Pattern as[code[Bound Mask]]. exists code. split;first exact Bound.
   unfold MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern in Mask |- *.
   change(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=low 32(Store.acc 8378%num issue))in Word.
   rewrite Decoded Word(low_low _ (erefl true:32<=32))in Mask. exact Mask. }
 have[last[_[_[BoundWB Rest]]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices k s0 tokens(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k s0 tokens stores History).
 rewrite(EXFunctionHistory.EXFunctionHistory.record_issue_old k(ActualRegisterLane.ActualRegisterLane.lane_store before)stores(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens)owner BoundWB WB)in At.
 have Raw:=DUTMemoryStoreNoWriteEnable.DUTMemoryStoreNoWriteEnable.recorded_store_no_write choices k s0 tokens stores History owner issue At IssuePattern.
 have NoWrite:=WBRecordedNoWrite.WBRecordedNoWrite.same_history_wb_no_write choices k s0 tokens stores History older i0 before owner issue WB At Raw.
 exists issue. exact(conj WB(conj At(conj IssuePattern(conj PhysicalReset NoWrite)))).
Qed.
Theorem store_owner_phase_hold choices k older i0 s0 i1 s1 tokens stores
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=true ->
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store after)) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state after).
Proof.
 move=>History Evaluate Slot RefReset Pattern Prior.
 have[issue[WB[At[Ordinary[Reset NoWrite]]]]]:=surviving_checker_store_controls choices k older i0 s0 i1 s1 tokens stores before after owner History Evaluate Slot Pattern.
 exact(MemoryStoreRFPhaseHold.MemoryStoreRFPhaseHold.store_phase_hold choices _ _ _ _ _ _ _ before after Reset NoWrite RefReset Pattern Prior).
Qed.
Theorem observed_store_phase_hold choices k older i0 s0 i1 s1 tokens stores
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=true ->
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store after)) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state after).
Proof.
 move=>History Evaluate RefReset Pattern Prior.
 have Next:=EXFunctionHistory.EXFunctionHistory.origin_next choices k older i0 s0 i1 s1 tokens stores before after History Evaluate.
 have[_[_ Valid]]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k.+1 s1 _(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ Next)_(ActualFlatEdgeView.ActualFlatEdgeView.view_root after).
 have[Active _]:=ordinary_decodes_raw after Pattern.
 unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.active in Valid.
 change(EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens))= ~~is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store after)))in Valid.
 rewrite Active in Valid.
 destruct(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens))as[owner|]eqn:Slot;last discriminate Valid.
 exact(store_owner_phase_hold choices k older i0 s0 i1 s1 tokens stores before after owner History Evaluate Slot RefReset Pattern Prior).
Qed.
Print Assumptions surviving_checker_store_controls.
Print Assumptions store_owner_phase_hold.
Print Assumptions observed_store_phase_hold.
End MemoryStoreOwnerRFPhaseHold.
