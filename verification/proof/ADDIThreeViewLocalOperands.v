From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ADDIRecordedImmediate RFPhaseDirectSelectedRead.
From NutProof Require ADDIRecordedIssueFields EXRecordedALUOperands ReferenceADDIThreeViewFields ReferenceADDIInstructionFields EXFunctionHistoryRaw EXWBCheckerOrderedHistory CSRResetBubbles MscratchPhaseControl PipelineResetCoherence MscratchWDataBindings MscratchDataTypes.
Module ADDIThreeViewLocalOperands.


Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids.
Lemma record_before cycle store stores owner : Nat.lt owner cycle ->
 EXFunctionHistory.EXFunctionHistory.record_issue cycle store stores owner=stores owner.
Proof.
 move=> Earlier. unfold EXFunctionHistory.EXFunctionHistory.record_issue.
 case:(is_zero(Store.acc 8324%num store));first reflexivity.
 case Equal:(Nat.eqb owner cycle);last reflexivity.
 apply Nat.eqb_eq in Equal. subst owner. lia.
Qed.
Lemma checker_owner_from_valid choices cycle older i0 s0 i1 s1 i2 s2
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle cycle) older i0 s0)
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle cycle.+1) s0 i1 s1)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle cycle.+2) s1 i2 s2) tokens owner :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 is_zero(Store.acc 9772%num (ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle.+1 (ActualRegisterLane.ActualRegisterLane.lane_store middle)
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle (ActualRegisterLane.ActualRegisterLane.lane_store dut) tokens))=Some owner.
Proof.
 move=> Owner Valid.
 have Formula:=CSRResetBubbles.CSRResetBubbles.checker_valid_three_views choices _ _ _ _ _ _ _ _ _ _ dut middle reference.
 have Gates:is_zero(Store.acc 41544%num (ActualRegisterLane.ActualRegisterLane.lane_store middle)) &&
 (is_zero(Store.acc 41544%num (ActualRegisterLane.ActualRegisterLane.lane_store dut)) &&
 is_zero(Store.acc 8320%num (ActualRegisterLane.ActualRegisterLane.lane_store dut)) &&
 ~~is_zero(Store.acc 8256%num (ActualRegisterLane.ActualRegisterLane.lane_store dut)))=true.
 { case Test:(is_zero(Store.acc 41544%num (ActualRegisterLane.ActualRegisterLane.lane_store middle)) &&
 (is_zero(Store.acc 41544%num (ActualRegisterLane.ActualRegisterLane.lane_store dut)) &&
 is_zero(Store.acc 8320%num (ActualRegisterLane.ActualRegisterLane.lane_store dut)) &&
 ~~is_zero(Store.acc 8256%num (ActualRegisterLane.ActualRegisterLane.lane_store dut))));first reflexivity.
   rewrite Test in Formula. rewrite Formula in Valid. discriminate Valid. }
 move/andP:Gates=>[MiddleReset Rest]. move/andP:Rest=>[Both Consume]. move/andP:Both=>[DutReset Flush].
 have DReset:is_zero(Store.acc 1297%num (ActualRegisterLane.ActualRegisterLane.lane_store dut))=true by rewrite -(MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal dut).
 have [_ RReset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices _ _ _ _ middle.
 have MReset:is_zero(Store.acc 7922%num (ActualRegisterLane.ActualRegisterLane.lane_store middle))=true by rewrite RReset -(MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal middle).
 change ((if is_zero(Store.acc 7922%num (ActualRegisterLane.ActualRegisterLane.lane_store middle)) then
 (if is_zero(Store.acc 1297%num (ActualRegisterLane.ActualRegisterLane.lane_store dut)) && is_zero(Store.acc 8320%num (ActualRegisterLane.ActualRegisterLane.lane_store dut)) && ~~is_zero(Store.acc 8256%num (ActualRegisterLane.ActualRegisterLane.lane_store dut)) then EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens else None) else None)=Some owner).
 by rewrite MReset DReset Flush Consume Owner.
Qed.
Lemma function_alias choices cycle states tokens stores previous inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 Store.acc 41539%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>History Owner.
 have Observed:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_function_correspondence choices cycle states tokens stores History _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view) owner Owner.
 have[_ Raw]:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_raw_functions choices cycle states tokens stores History _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view) owner Owner.
 have Alias:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41539%num 7966%num 7
 ltac:(apply MscratchWDataBindings.MscratchWDataBindings.pending;unfold MscratchWDataBindings.MscratchWDataBindings.statements;do 28 right;left;reflexivity)
 (MscratchDataTypes.MscratchDataTypes.wire_type view 41539%num(Fuint 7)ltac:(unfold MscratchDataTypes.MscratchDataTypes.wires;left;reflexivity)).
 rewrite Alias Raw ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
 exact(Logic.eq_sym Observed).
Qed.
Theorem actual_three_view_operands choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states
 (dut:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)
 (middle:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)middle_states reference_inputs reference_states)owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store middle))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state middle)) ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 7 64 ->
 is_zero(Store.acc 34651%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 is_zero(Store.acc 41233%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)=Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference) /\
 Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)=Store.acc 23896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference).
Proof.
 move=>History EvalMiddle EvalReference Previous Owner Function Active Accept.
 have Pattern:=ReferenceADDIThreeViewFields.ReferenceADDIThreeViewFields.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference Active Accept.
 have LeftIndex:=ReferenceADDIThreeViewFields.ReferenceADDIThreeViewFields.selected_three_view_indices choices _ _ _ _ _ _ _ _ _ _ dut middle reference Active Accept.
 have[Valid _]:=ReferenceADDIInstructionFields.ReferenceADDIInstructionFields.active_instruction reference Active Accept.
 have Operation:Store.acc 41539%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 7 64 by rewrite(function_alias choices cycle states tokens stores previous inputs dut owner History Owner).
 have[left_issue[LeftAt[LeftKind LeftField]]]:=ADDIRecordedIssueFields.ADDIRecordedIssueFields.same_owner_left_fields choices cycle states tokens stores previous inputs dut owner History Owner Operation Pattern.
 have[issue[ex1[wb1[ex2[wb2[At[Flags[Left Right]]]]]]]]:=EXRecordedALUOperands.EXRecordedALUOperands.same_owner_operands choices cycle states tokens stores History previous inputs dut owner Owner.
 rewrite At in LeftAt. injection LeftAt as EqualLeft. subst left_issue.
 have RecordedFunction:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_function_correspondence choices cycle states tokens stores History _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root dut)owner Owner.
 rewrite At in RecordedFunction. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in RecordedFunction.
 have IssueFunction:LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 8336%num issue)=from_nat 7 64 by rewrite -RecordedFunction Function.
 pose middle_tokens:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)tokens.
 pose middle_stores:=EXFunctionHistory.EXFunctionHistory.record_issue cycle(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)stores.
 pose reference_tokens:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle.+1(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store middle)middle_tokens.
 pose reference_stores:=EXFunctionHistory.EXFunctionHistory.record_issue cycle.+1(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store middle)middle_stores.
 have MiddleHistory:EXFunctionHistory.EXFunctionHistory.origin_history choices cycle.+1 middle_states middle_tokens middle_stores:=EXFunctionHistory.EXFunctionHistory.origin_next choices cycle previous inputs states middle_inputs middle_states tokens stores dut middle History EvalMiddle.
 have ReferenceHistory:EXFunctionHistory.EXFunctionHistory.origin_history choices cycle.+2 reference_states reference_tokens reference_stores:=EXFunctionHistory.EXFunctionHistory.origin_next choices cycle.+1 states middle_inputs middle_states reference_inputs reference_states middle_tokens middle_stores middle reference MiddleHistory EvalReference.
 have Checker:EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token reference_tokens=Some owner:=checker_owner_from_valid choices cycle previous inputs states middle_inputs middle_states reference_inputs reference_states dut middle reference tokens owner Owner Valid.
 have[last[_[Bound _]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices cycle states tokens(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices cycle states tokens stores History).
 have Earlier:Nat.lt owner cycle by rewrite Owner /EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.bounded in Bound.
 have ReferenceAt:reference_stores owner=Some issue.
 { unfold reference_stores,middle_stores. rewrite(record_before cycle.+1 _ _ owner ltac:(lia))(record_before cycle _ _ owner Earlier). exact At. }
 have LI:Store.acc 21679%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference)=Store.acc 8099%num issue by rewrite LeftIndex LeftField.
 have[ledger_state[ledger_events[LedgerRoot[Ledger Rest]]]]:=ReferenceRFActiveEffect.ReferenceRFActiveEffect.same_issue_reference_ledger choices cycle.+1 middle_states middle_tokens middle_stores MiddleHistory.
 have LRead:=RFPhaseDirectSelectedRead.RFPhaseDirectSelectedRead.selected_read_from_before choices cycle.+1 states middle_inputs middle_states reference_inputs reference_states middle_tokens middle_stores ledger_events Ledger middle reference owner issue ex1 wb1 ex2 wb2 false EvalReference Checker ReferenceAt Flags LeftKind LI Previous.
 have RRead:=ADDIRecordedImmediate.ADDIRecordedImmediate.selected_immediate choices cycle.+2 reference_states reference_tokens reference_stores ReferenceHistory reference owner issue ex2 wb2 ReferenceAt Checker Active Accept IssueFunction.
 split;[by rewrite Left|by rewrite Right].
Qed.
Print Assumptions function_alias.
Print Assumptions actual_three_view_operands.
End ADDIThreeViewLocalOperands.
