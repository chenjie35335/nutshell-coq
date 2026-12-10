From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require RFOperandIndexedReadBridge RFOperandIndexedSelectedRead RFIndexedView RFOperandIndexedViewSelectedRead.
From NutProof Require ReferenceBranchSelection BranchRecordedOperands ReferenceBranchInstructionFields EXRecordedALUOperands EXFunctionFUHistory ADDIThreeViewLocalOperands RFPhaseDirectReadBridge EXWBCheckerOrderedHistory EXFunctionHistoryRaw.
Module BranchThreeViewIndexedOperands.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module H:=EXFunctionHistory.EXFunctionHistory.
Module O:=ADDIThreeViewLocalOperands.ADDIThreeViewLocalOperands.
Module RF:=RFPhaseCorrespondence.RFPhaseCorrespondence.
Definition source_relation (reference_store:Store.t)(state:C.module_state):Prop:=
 forall right, RFOperandIndexedReadBridge.RFOperandIndexedReadBridge.indexed_relation (to_nat(Store.acc(if right then 36247%num else 21679%num)reference_store))state.
Theorem actual_three_view_operands choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states
 (dut:V.edge_view choices(F.Cycle cycle)previous inputs states)
 (middle:V.edge_view choices(F.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:V.edge_view choices(F.Cycle cycle.+2)middle_states reference_inputs reference_states)owner n:
 n<6 ->H.origin_history choices cycle states tokens stores ->
 R.eval_module choices(F.Cycle cycle.+1)1[::lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 R.eval_module choices(F.Cycle cycle.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 (is_zero(Store.acc 1297%num(A.lane_store middle))=true ->source_relation (A.lane_store reference)(V.view_state middle)) ->
 T.ex_token tokens=Some owner ->Store.acc 7967%num(A.lane_store dut)=from_nat 3 0 ->
 is_zero(Store.acc(ReferenceBranchSelection.ReferenceBranchSelection.guard n)(A.lane_store reference))=false ->
 Store.acc 41619%num(A.lane_store dut)=Store.acc 20102%num(A.lane_store reference) /\
 Store.acc 41618%num(A.lane_store dut)=Store.acc 22466%num(A.lane_store reference).
Proof.
 move=>Bound History EvalMiddle EvalReference Previous Owner Unit Active.
 have[Valid _]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction reference n Bound Active.
 have[issue[ex1[wb1[ex2[wb2[At[Flags[Left Right]]]]]]]]:=EXRecordedALUOperands.EXRecordedALUOperands.same_owner_operands choices cycle states tokens stores History previous inputs dut owner Owner.
 have RecordedFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu choices cycle states tokens stores History _(V.view_root dut)owner Owner.
 rewrite At in RecordedFU. cbn[H.field_value]in RecordedFU.
 have IssueUnit:C.fit(Fuint 3)(Store.acc 8337%num issue)=from_nat 3 0 by rewrite -RecordedFU Unit.
 pose middle_tokens:=T.advance_tokens cycle(A.lane_store dut)tokens.
 pose middle_stores:=H.record_issue cycle(A.lane_store dut)stores.
 pose reference_tokens:=T.advance_tokens cycle.+1(A.lane_store middle)middle_tokens.
 pose reference_stores:=H.record_issue cycle.+1(A.lane_store middle)middle_stores.
 have MiddleHistory:H.origin_history choices cycle.+1 middle_states middle_tokens middle_stores:=H.origin_next choices cycle previous inputs states middle_inputs middle_states tokens stores dut middle History EvalMiddle.
 have ReferenceHistory:H.origin_history choices cycle.+2 reference_states reference_tokens reference_stores:=H.origin_next choices cycle.+1 states middle_inputs middle_states reference_inputs reference_states middle_tokens middle_stores middle reference MiddleHistory EvalReference.
 have Checker:T.checker_token reference_tokens=Some owner:=O.checker_owner_from_valid choices cycle previous inputs states middle_inputs middle_states reference_inputs reference_states dut middle reference tokens owner Owner Valid.
 have[last[_[TokenBound _]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices cycle states tokens(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices cycle states tokens stores History).
 have Earlier:Nat.lt owner cycle by rewrite Owner /EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.bounded in TokenBound.
 have ReferenceAt:reference_stores owner=Some issue.
 { unfold reference_stores,middle_stores. rewrite(O.record_before cycle.+1 _ _ owner ltac:(lia))(O.record_before cycle _ _ owner Earlier). exact At. }
 have[Kind[RightKind[Index RightIndex]]]:=BranchRecordedOperands.BranchRecordedOperands.actual_recorded_operands choices cycle.+2 reference_states reference_tokens reference_stores ReferenceHistory reference owner issue n Bound ReferenceAt Checker Active IssueUnit.
 have[ledger_state[ledger_events[LedgerRoot[Ledger Rest]]]]:=ReferenceRFActiveEffect.ReferenceRFActiveEffect.same_issue_reference_ledger choices cycle.+1 middle_states middle_tokens middle_stores MiddleHistory.
 have WantedLeft:EXIssueOperandSelection.EXIssueOperandSelection.source_index false issue=to_nat(Store.acc 21679%num(A.lane_store reference)).
 { unfold EXIssueOperandSelection.EXIssueOperandSelection.source_index. cbn[ForwardingWriterMatchCone.ForwardingWriterMatchCone.source]. by rewrite -Index. }
 have LeftIH:is_zero(Store.acc 1297%num(A.lane_store middle))=true ->RFOperandIndexedReadBridge.RFOperandIndexedReadBridge.indexed_relation(EXIssueOperandSelection.EXIssueOperandSelection.source_index false issue)(V.view_state middle).
 { move=>Clear. rewrite WantedLeft. exact(Previous Clear false). }
 have LRead:=RFOperandIndexedSelectedRead.RFOperandIndexedSelectedRead.selected_read_from_before_indexed choices cycle.+1 states middle_inputs middle_states reference_inputs reference_states middle_tokens middle_stores ledger_events Ledger middle reference owner issue ex1 wb1 ex2 wb2 false EvalReference Checker ReferenceAt Flags Kind Index LeftIH.
 have WantedRight:EXIssueOperandSelection.EXIssueOperandSelection.source_index true issue=to_nat(Store.acc 36247%num(A.lane_store reference)).
 { unfold EXIssueOperandSelection.EXIssueOperandSelection.source_index. cbn[ForwardingWriterMatchCone.ForwardingWriterMatchCone.source]. by rewrite -RightIndex. }
 have RightIH:is_zero(Store.acc 1297%num(A.lane_store middle))=true ->RFOperandIndexedReadBridge.RFOperandIndexedReadBridge.indexed_relation(EXIssueOperandSelection.EXIssueOperandSelection.source_index true issue)(V.view_state middle).
 { move=>Clear. rewrite WantedRight. exact(Previous Clear true). }
 have RRead:=RFOperandIndexedSelectedRead.RFOperandIndexedSelectedRead.selected_read_from_before_indexed choices cycle.+1 states middle_inputs middle_states reference_inputs reference_states middle_tokens middle_stores ledger_events Ledger middle reference owner issue ex1 wb1 ex2 wb2 true EvalReference Checker ReferenceAt Flags RightKind RightIndex RightIH.
 split;[by rewrite Left|by rewrite Right].
Qed.
Print Assumptions actual_three_view_operands.
End BranchThreeViewIndexedOperands.
