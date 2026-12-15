From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceCBPrimeSource RFIssueZeroOperands CBRecordedOperands ReferenceJALRInstructionFields EXRecordedALUOperands EXFunctionFUHistory ADDIThreeViewLocalOperands RFPhaseDirectSelectedRead EXWBCheckerOrderedHistory EXFunctionHistoryRaw.
Module CBThreeViewLocalOperands.













(* Shared RF is the preceding induction hypothesis at the actual middle
   view. The source instruction, read index and immediate are all recovered
   from this one real owner history; none is supplied as an equality cut. *)
Theorem actual_three_view_operands choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)middle_states reference_inputs reference_states)owner op:
 CBranchSourceFields.CBranchSourceFields.branch_op op ->EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store middle))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state middle)) ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 3 0 ->
 is_zero(Store.acc (IMCCControlCapture.IMCCControlCapture.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 Store.acc 41619%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=Store.acc(ReferenceCBPrimeSource.ReferenceCBPrimeSource.source(CBRecordedOperands.CBRecordedOperands.refop op))(ActualRegisterLane.ActualRegisterLane.lane_store reference) /\
 Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=zeros 64.
Proof.
 move=>Cases History EvalMiddle EvalReference Previous Owner Unit Active.
 have Valid:=proj1(CControlReferencePatterns.CControlReferencePatterns.active_instruction reference op Active).
 have[issue[ex1[wb1[ex2[wb2[At[Flags[Left Right]]]]]]]]:=EXRecordedALUOperands.EXRecordedALUOperands.same_owner_operands choices cycle states tokens stores History previous inputs dut owner Owner.
 have RecordedFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu choices cycle states tokens stores History _(ActualFlatEdgeView.ActualFlatEdgeView.view_root dut)owner Owner.
 rewrite At in RecordedFU. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in RecordedFU.
 have IssueUnit:LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue)=from_nat 3 0 by rewrite -RecordedFU Unit.
 pose middle_tokens:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store dut)tokens.
 pose middle_stores:=EXFunctionHistory.EXFunctionHistory.record_issue cycle(ActualRegisterLane.ActualRegisterLane.lane_store dut)stores.
 pose reference_tokens:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)middle_tokens.
 pose reference_stores:=EXFunctionHistory.EXFunctionHistory.record_issue cycle.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)middle_stores.
 have MiddleHistory:EXFunctionHistory.EXFunctionHistory.origin_history choices cycle.+1 middle_states middle_tokens middle_stores:=EXFunctionHistory.EXFunctionHistory.origin_next choices cycle previous inputs states middle_inputs middle_states tokens stores dut middle History EvalMiddle.
 have ReferenceHistory:EXFunctionHistory.EXFunctionHistory.origin_history choices cycle.+2 reference_states reference_tokens reference_stores:=EXFunctionHistory.EXFunctionHistory.origin_next choices cycle.+1 states middle_inputs middle_states reference_inputs reference_states middle_tokens middle_stores middle reference MiddleHistory EvalReference.
 have Checker:EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token reference_tokens=Some owner:=ADDIThreeViewLocalOperands.ADDIThreeViewLocalOperands.checker_owner_from_valid choices cycle previous inputs states middle_inputs middle_states reference_inputs reference_states dut middle reference tokens owner Owner Valid.
 have[last[_[Bound _]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices cycle states tokens(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices cycle states tokens stores History).
 have Earlier:Nat.lt owner cycle by rewrite Owner /EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.bounded in Bound.
 have ReferenceAt:reference_stores owner=Some issue.
 { unfold reference_stores,middle_stores. rewrite(ADDIThreeViewLocalOperands.ADDIThreeViewLocalOperands.record_before cycle.+1 _ _ owner ltac:(lia))(ADDIThreeViewLocalOperands.ADDIThreeViewLocalOperands.record_before cycle _ _ owner Earlier). exact At. }
 have[Kind[RightKind[Index RightIndex]]]:=CBRecordedOperands.CBRecordedOperands.actual_recorded_operands choices cycle.+2 reference_states reference_tokens reference_stores ReferenceHistory reference owner issue op Cases ReferenceAt Checker Active IssueUnit.
 have[ledger_state[ledger_events[LedgerRoot[Ledger Rest]]]]:=ReferenceRFActiveEffect.ReferenceRFActiveEffect.same_issue_reference_ledger choices cycle.+1 middle_states middle_tokens middle_stores MiddleHistory.
 have[actual[Recorded Reads]]:=RFPhaseDirectReadBridge.RFPhaseDirectReadBridge.reads_from_before choices cycle.+1 states middle_inputs middle_states reference_inputs reference_states middle_tokens middle_stores ledger_events Ledger middle reference owner EvalReference Checker Previous.
 change(reference_stores owner=Some actual)in Recorded.
 rewrite ReferenceAt in Recorded. injection Recorded as Equal. subst actual.
 have Read:=Reads false Kind.
 have LeftSelected:=RFSelectedRegisterReadAgreement.RFSelectedRegisterReadAgreement.recorded_left_selected choices cycle.+2 reference_states reference_tokens reference_stores ReferenceHistory owner issue ex1 wb1 ex2 wb2 ReferenceAt Flags Kind.
 have RightSelected:=RFSelectedRegisterRightReadAgreement.RFSelectedRegisterRightReadAgreement.recorded_right_selected choices cycle.+2 reference_states reference_tokens reference_stores ReferenceHistory owner issue ex1 wb1 ex2 wb2 ReferenceAt Flags RightKind.
 have RefActive:is_zero(Store.acc(ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.guard(CBRecordedOperands.CBRecordedOperands.refop op))(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false.
 { destruct Cases as[Case|Case];subst op;exact Active. }
 have RefRead:=ReferenceCBPrimeSource.ReferenceCBPrimeSource.actual_operand reference(CBRecordedOperands.CBRecordedOperands.refop op) RefActive.
 have RefIndex:=ReferenceCBPrimeSource.ReferenceCBPrimeSource.actual_index reference(CBRecordedOperands.CBRecordedOperands.refop op) RefActive. rewrite RefIndex in Index.
 have ZeroIndex:EXIssueOperandSelection.EXIssueOperandSelection.source_index true issue=0.
 { rewrite /EXIssueOperandSelection.EXIssueOperandSelection.source_index RightIndex. reflexivity. }
 have Zero:=RFIssueZeroOperands.RFIssueZeroOperands.recorded_zero choices cycle.+2 reference_states reference_tokens reference_stores ReferenceHistory owner issue true ReferenceAt ZeroIndex RightKind.
 split.
 - rewrite Left LeftSelected Read RefRead. rewrite Index. reflexivity.
 - rewrite Right RightSelected Zero. reflexivity.

Qed.
Print Assumptions actual_three_view_operands.
End CBThreeViewLocalOperands.
