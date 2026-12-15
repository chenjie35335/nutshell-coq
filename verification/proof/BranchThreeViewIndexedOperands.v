From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require RFOperandIndexedReadBridge RFOperandIndexedSelectedRead RFIndexedView RFOperandIndexedViewSelectedRead.
From NutProof Require ReferenceBranchSelection BranchRecordedOperands ReferenceBranchInstructionFields EXRecordedALUOperands EXFunctionFUHistory ADDIThreeViewLocalOperands RFPhaseDirectReadBridge EXWBCheckerOrderedHistory EXFunctionHistoryRaw.
Module BranchThreeViewIndexedOperands.









Definition source_relation (reference_store:Store.t)(state:firrtl.LoCircuit.LoCircuit.module_state):Prop:=
 forall right, RFOperandIndexedReadBridge.RFOperandIndexedReadBridge.indexed_relation (to_nat(Store.acc(if right then 36247%num else 21679%num)reference_store))state.
Theorem actual_three_view_operands choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states
 (dut:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)
 (middle:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle cycle.+2)middle_states reference_inputs reference_states)owner n:
 n<6 ->NutProof.EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states tokens stores ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle cycle.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store middle))=true ->source_relation (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state middle)) ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 3 0 ->
 is_zero(Store.acc(ReferenceBranchSelection.ReferenceBranchSelection.guard n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)=Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference) /\
 Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)=Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference).
Proof.
 move=>Bound History EvalMiddle EvalReference Previous Owner Unit Active.
 have[Valid _]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction reference n Bound Active.
 have[issue[ex1[wb1[ex2[wb2[At[Flags[Left Right]]]]]]]]:=EXRecordedALUOperands.EXRecordedALUOperands.same_owner_operands choices cycle states tokens stores History previous inputs dut owner Owner.
 have RecordedFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu choices cycle states tokens stores History _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root dut)owner Owner.
 rewrite At in RecordedFU. cbn[NutProof.EXFunctionHistory.EXFunctionHistory.field_value]in RecordedFU.
 have IssueUnit:firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue)=from_nat 3 0 by rewrite -RecordedFU Unit.
 pose middle_tokens:=NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)tokens.
 pose middle_stores:=NutProof.EXFunctionHistory.EXFunctionHistory.record_issue cycle(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)stores.
 pose reference_tokens:=NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle.+1(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store middle)middle_tokens.
 pose reference_stores:=NutProof.EXFunctionHistory.EXFunctionHistory.record_issue cycle.+1(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store middle)middle_stores.
 have MiddleHistory:NutProof.EXFunctionHistory.EXFunctionHistory.origin_history choices cycle.+1 middle_states middle_tokens middle_stores:=NutProof.EXFunctionHistory.EXFunctionHistory.origin_next choices cycle previous inputs states middle_inputs middle_states tokens stores dut middle History EvalMiddle.
 have ReferenceHistory:NutProof.EXFunctionHistory.EXFunctionHistory.origin_history choices cycle.+2 reference_states reference_tokens reference_stores:=NutProof.EXFunctionHistory.EXFunctionHistory.origin_next choices cycle.+1 states middle_inputs middle_states reference_inputs reference_states middle_tokens middle_stores middle reference MiddleHistory EvalReference.
 have Checker:NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token reference_tokens=Some owner:=NutProof.ADDIThreeViewLocalOperands.ADDIThreeViewLocalOperands.checker_owner_from_valid choices cycle previous inputs states middle_inputs middle_states reference_inputs reference_states dut middle reference tokens owner Owner Valid.
 have[last[_[TokenBound _]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices cycle states tokens(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices cycle states tokens stores History).
 have Earlier:Nat.lt owner cycle by rewrite Owner /EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.bounded in TokenBound.
 have ReferenceAt:reference_stores owner=Some issue.
 { unfold reference_stores,middle_stores. rewrite(NutProof.ADDIThreeViewLocalOperands.ADDIThreeViewLocalOperands.record_before cycle.+1 _ _ owner ltac:(lia))(NutProof.ADDIThreeViewLocalOperands.ADDIThreeViewLocalOperands.record_before cycle _ _ owner Earlier). exact At. }
 have[Kind[RightKind[Index RightIndex]]]:=BranchRecordedOperands.BranchRecordedOperands.actual_recorded_operands choices cycle.+2 reference_states reference_tokens reference_stores ReferenceHistory reference owner issue n Bound ReferenceAt Checker Active IssueUnit.
 have[ledger_state[ledger_events[LedgerRoot[Ledger Rest]]]]:=ReferenceRFActiveEffect.ReferenceRFActiveEffect.same_issue_reference_ledger choices cycle.+1 middle_states middle_tokens middle_stores MiddleHistory.
 have WantedLeft:EXIssueOperandSelection.EXIssueOperandSelection.source_index false issue=to_nat(Store.acc 21679%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference)).
 { unfold EXIssueOperandSelection.EXIssueOperandSelection.source_index. cbn[ForwardingWriterMatchCone.ForwardingWriterMatchCone.source]. by rewrite -Index. }
 have LeftIH:is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store middle))=true ->RFOperandIndexedReadBridge.RFOperandIndexedReadBridge.indexed_relation(EXIssueOperandSelection.EXIssueOperandSelection.source_index false issue)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state middle).
 { move=>Clear. rewrite WantedLeft. exact(Previous Clear false). }
 have LRead:=RFOperandIndexedSelectedRead.RFOperandIndexedSelectedRead.selected_read_from_before_indexed choices cycle.+1 states middle_inputs middle_states reference_inputs reference_states middle_tokens middle_stores ledger_events Ledger middle reference owner issue ex1 wb1 ex2 wb2 false EvalReference Checker ReferenceAt Flags Kind Index LeftIH.
 have WantedRight:EXIssueOperandSelection.EXIssueOperandSelection.source_index true issue=to_nat(Store.acc 36247%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference)).
 { unfold EXIssueOperandSelection.EXIssueOperandSelection.source_index. cbn[ForwardingWriterMatchCone.ForwardingWriterMatchCone.source]. by rewrite -RightIndex. }
 have RightIH:is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store middle))=true ->RFOperandIndexedReadBridge.RFOperandIndexedReadBridge.indexed_relation(EXIssueOperandSelection.EXIssueOperandSelection.source_index true issue)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state middle).
 { move=>Clear. rewrite WantedRight. exact(Previous Clear true). }
 have RRead:=RFOperandIndexedSelectedRead.RFOperandIndexedSelectedRead.selected_read_from_before_indexed choices cycle.+1 states middle_inputs middle_states reference_inputs reference_states middle_tokens middle_stores ledger_events Ledger middle reference owner issue ex1 wb1 ex2 wb2 true EvalReference Checker ReferenceAt Flags RightKind RightIndex RightIH.
 split;[by rewrite Left|by rewrite Right].
Qed.
Print Assumptions actual_three_view_operands.
End BranchThreeViewIndexedOperands.
