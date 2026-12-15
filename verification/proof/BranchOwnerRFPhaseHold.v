From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require ActualFlatEdgeView ActualRegisterLane BranchRFPhaseHold CheckerIssueStoreOrigin DUTBranchNoWriteEnable EXFunctionHistory EXFunctionHistoryRaw EXFunctionJointHistory EXTokenHistoryValidity EXWriteEnableHistory EffectiveWriteIntent EffectiveWriteIntentBindings MscratchInstructionFields ParameterizedRFTransitionCone PipelineResetCoherence ReferenceInstructionNormalization ScoreboardCoverageBase ScoreboardWBWriterOrigin WBUControlFields.
Module BranchOwnerRFPhaseHold.
(* DUTMemoryRequestDescriptor.v, lines 14-15. *)
Local Lemma low32_fit64 word : low 32(LoCircuit.LoCircuit.fit(Fuint 64)word)=low 32 word.
Proof. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. exact(@low_low word 32 64 Logic.eq_refl). Qed.

(* EXMemoryCheckerIssueWord.v, lines 8-25. *)
Local Lemma checker_word_low word : EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.checker_word word=low 32 word.
Proof.
 change(MscratchInstructionFields.MscratchInstructionFields.checker_expression word=low 32 word).
 by rewrite MscratchInstructionFields.MscratchInstructionFields.checker_expression_low low32_fit64.
Qed.
Local Theorem actual_checker_issue_word choices k states tokens stores state owner :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->LoCircuit.LoCircuit.state_at [::] states=Some state ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 exists issue,stores owner=Some issue /\ Store.acc 9773%num(LoCircuit.LoCircuit.current_values state)=low 32(Store.acc 8378%num issue).
Proof.
 move=> History Root Slot.
 have [issue At]:=CheckerIssueStoreOrigin.CheckerIssueStoreOrigin.checker_has_recorded_issue_store choices k states tokens stores History owner Slot.
 have [words [Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have [_ [_ Instructions]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words state Root.
 have Word:=Instructions owner Slot.
 rewrite(Projection owner)At in Word. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Word.
 exists issue. split;first exact At. by rewrite Word checker_word_low.
Qed.

(* DUTPhysicalWriteOrigin.v, lines 8-34. *)
Local Theorem write_resident {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)index:
 Store.acc 8029%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 8027%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 5 index ->
 ScoreboardCoverageBase.ScoreboardCoverageBase.resident_writer(ActualRegisterLane.ActualRegisterLane.lane_store view)7568%num 7476%num 7474%num index.
Proof.
 move=>Write Destination.
 have [Wen Live]:=proj1(EffectiveWriteIntent.EffectiveWriteIntent.wb_qualified_write_iff view)Write.
 have LiveAlias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 7921%num 7568%num 1
 ltac:(apply EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.control_equation_pending;cbn[EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.control_equation_statements List.In];tauto)
 ltac:(apply WBUControlFields.WBUControlFields.control_type;cbn[WBUControlBindings.WBUControlBindings.control_frontier List.In];tauto).
 rewrite LiveAlias in Live.
 rewrite(WBUControlFields.WBUControlFields.observed_wen_payload view)in Wen.
 unfold ScoreboardCoverageBase.ScoreboardCoverageBase.resident_writer.
 split;first by rewrite Live. split;first by rewrite Wen.
 rewrite -(WBUControlFields.WBUControlFields.observed_dest view). exact Destination.
Qed.
Local Theorem next_write_resident choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)index:
 Store.acc 8029%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::true] ->
 Store.acc 8027%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 5 index ->
 ScoreboardCoverageBase.ScoreboardCoverageBase.resident_writer(ActualRegisterLane.ActualRegisterLane.lane_store before)7680%num 7588%num 7586%num index.
Proof.
 move=>Write Destination.
 exact(proj2(ScoreboardWBWriterOrigin.ScoreboardWBWriterOrigin.next_wb_writer_origin choices p0 p1 older i0 s0 i1 s1 before after index(write_resident after index Write Destination))).
Qed.

(* PipelineRawNoWriteStep.v, lines 8-28. *)
Local Theorem next_no_physical_write choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 7963%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false] ->
 Store.acc 8029%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false].
Proof.
 move=>Raw.
 have Word:=EffectiveWriteIntent.EffectiveWriteIntent.wb_qualified_write after.
 case Active:(~~is_zero(Store.acc 7875%num(ActualRegisterLane.ActualRegisterLane.lane_store after))&&~~is_zero(Store.acc 7921%num(ActualRegisterLane.ActualRegisterLane.lane_store after)))in Word;last exact Word.
 have Dest:=WBUControlFields.WBUControlFields.observed_dest after.
 have Size:size(Store.acc 8027%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=5.
 { rewrite Dest ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
 have Encoding:Store.acc 8027%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 5(to_nat(Store.acc 8027%num(ActualRegisterLane.ActualRegisterLane.lane_store after))).
 { symmetry. rewrite -Size. exact(from_nat_to_nat _). }
 have Resident:=next_write_resident choices p0 p1 older i0 s0 i1 s1 before after _ Word Encoding.
 destruct Resident as[Live[Wen RD]].
 have Typ:=EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.field_type before 7963%num(Fuint 1)ltac:(cbn[EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.fields List.In];tauto).
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection before 7963%num 7588%num 1 ltac:(apply EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.control_equation_pending;cbn[EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.control_equation_statements List.In];tauto)Typ.
 change(is_zero(LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 7588%num(ActualRegisterLane.ActualRegisterLane.lane_store before)))=false)in Wen.
 rewrite -Alias Raw in Wen. discriminate Wen.
Qed.

(* EXMemoryReportJointWitness.v, lines 28-34. *)
Local Lemma record_issue_preserves_older k store origin id : id<k -> EXFunctionHistory.EXFunctionHistory.record_issue k store origin id=origin id.
Proof.
 intros Earlier. unfold EXFunctionHistory.EXFunctionHistory.record_issue.
 destruct(is_zero(Store.acc 8324%num store));first reflexivity.
 case Equal:(Nat.eqb id k);last reflexivity.
 apply Nat.eqb_eq in Equal. subst id. rewrite ltnn in Earlier. discriminate Earlier.
Qed.

(* EXMemoryReportJointWitness.v, lines 93-100. *)
Local Lemma source_ex_bound choices k states tokens stores id :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id ->id<k.
Proof.
 intros History Slot.
 have [last [_ [Bound Rest]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices k states tokens (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k states tokens stores History).
 unfold EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.bounded in Bound. rewrite Slot in Bound.
 apply/ltP. exact Bound.
Qed.

(* WBRecordedNoWrite.v, lines 8-29. *)
Local Theorem same_history_wb_no_write choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)owner issue:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=Some owner ->stores owner=Some issue ->
 Store.acc 8333%num issue=[::false] ->Store.acc 8029%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Slot At Kind.
 destruct History as
 [initial_inputs initial k first_inputs first_states first_view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores before after History Evaluate].
 - discriminate Slot.
 - cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]in Slot.
   case Gate:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))&&is_zero(Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store before))&&~~is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store before)))in Slot;last discriminate Slot.
   have Bound:=source_ex_bound choices k s0 tokens stores owner History Slot.
   rewrite(record_issue_preserves_older k _ stores owner Bound)in At.
   have Raw:=EXWriteEnableHistory.EXWriteEnableHistory.same_issue_history_write_enable choices k s0 tokens stores History(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(ActualFlatEdgeView.ActualFlatEdgeView.view_root before)owner Slot.
   rewrite At in Raw. change(Store.acc 7963%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 8333%num issue))in Raw. rewrite Kind in Raw.
   have NoWrite:=next_no_physical_write choices _ _ _ _ _ _ _ before after Raw.
   have Same:ActualFlatEdgeView.ActualFlatEdgeView.view_state view=ActualFlatEdgeView.ActualFlatEdgeView.view_state after.
   { have One:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. have Two:=ActualFlatEdgeView.ActualFlatEdgeView.view_root after. rewrite One in Two. exact(Some_inj Two). }
   change(Store.acc 8029%num(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false]). rewrite Same. exact NoWrite.
Qed.

Lemma ordinary_not_default n:
 (n = 0 \/ n = 19) ->~BranchInstruction.BranchInstruction.ordinary_branch_pattern(from_nat 32 n).
Proof.
 move=>[->|->][code[Bound Pattern]].
 all: destruct code as[|[|[|[|[|[|code]]]]]];try discriminate Bound;vm_compute in Pattern;discriminate Pattern.
Qed.
Theorem ordinary_decodes_raw {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 BranchInstruction.BranchInstruction.ordinary_branch_pattern(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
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
Theorem surviving_checker_branch_controls choices k older i0 s0 i1 s1 tokens stores
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 BranchInstruction.BranchInstruction.ordinary_branch_pattern(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store after)) ->
 exists issue,EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=Some owner /\stores owner=Some issue /\
 BranchInstruction.BranchInstruction.ordinary_branch_pattern(Store.acc 8378%num issue) /\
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
 have[issue[At Word]]:=actual_checker_issue_word choices k.+1 s1 _ _(ActualFlatEdgeView.ActualFlatEdgeView.view_state after)owner Next(ActualFlatEdgeView.ActualFlatEdgeView.view_root after)SavedSlot.
 have[_ Decoded]:=ordinary_decodes_raw after Pattern.
 have IssuePattern:BranchInstruction.BranchInstruction.ordinary_branch_pattern(Store.acc 8378%num issue).
 { destruct Pattern as[code[Bound Mask]]. exists code. split;first exact Bound.
   unfold BranchInstruction.BranchInstruction.branch_pattern in Mask |- *.
   change(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=low 32(Store.acc 8378%num issue))in Word.
   rewrite Decoded Word(low_low _ (erefl true:32<=32))in Mask. exact Mask. }
 have[last[_[_[BoundWB Rest]]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices k s0 tokens(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k s0 tokens stores History).
 rewrite(EXFunctionHistory.EXFunctionHistory.record_issue_old k(ActualRegisterLane.ActualRegisterLane.lane_store before)stores(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens)owner BoundWB WB)in At.
 have Raw:=DUTBranchNoWriteEnable.DUTBranchNoWriteEnable.recorded_branch_no_write choices k s0 tokens stores History owner issue At IssuePattern.
 have NoWrite:=same_history_wb_no_write choices k s0 tokens stores History older i0 before owner issue WB At Raw.
 exists issue. exact(conj WB(conj At(conj IssuePattern(conj PhysicalReset NoWrite)))).
Qed.
Theorem branch_owner_phase_hold choices k older i0 s0 i1 s1 tokens stores
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=true ->
 BranchInstruction.BranchInstruction.ordinary_branch_pattern(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store after)) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state after).
Proof.
 move=>History Evaluate Slot RefReset Pattern Prior.
 have[issue[WB[At[Ordinary[Reset NoWrite]]]]]:=surviving_checker_branch_controls choices k older i0 s0 i1 s1 tokens stores before after owner History Evaluate Slot Pattern.
 exact(BranchRFPhaseHold.BranchRFPhaseHold.branch_phase_hold choices _ _ _ _ _ _ _ before after Reset NoWrite RefReset Pattern Prior).
Qed.
Theorem observed_branch_phase_hold choices k older i0 s0 i1 s1 tokens stores
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=true ->
 BranchInstruction.BranchInstruction.ordinary_branch_pattern(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store after)) ->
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
 exact(branch_owner_phase_hold choices k older i0 s0 i1 s1 tokens stores before after owner History Evaluate Slot RefReset Pattern Prior).
Qed.
End BranchOwnerRFPhaseHold.
