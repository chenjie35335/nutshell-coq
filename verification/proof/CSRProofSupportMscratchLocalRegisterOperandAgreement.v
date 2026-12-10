From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CSRProofSupportMscratchRegisterIndex CSRProofSupportMscratchOperandTransport RFPhaseDirectSelectedRead PipelineResetCoherence EXWBCheckerOrderedHistory.
Module CSRProofSupportMscratchLocalRegisterOperandAgreement.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Theorem checker_gates choices cycle older i0 s0 i1 s1
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)older i0 s0)
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)s0 i1 s1)tokens owner:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store dut)tokens))=Some owner ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner /\
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store middle))=true /\
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))=true /\
 is_zero(Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))=true /\
 is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))=false.
Proof.
 move=>Slot.
 change((if is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store middle))then(if is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))&&is_zero(Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))&&~~is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))then EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens else None)else None)=Some owner)in Slot.
 have[_ ResetEqual]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices _ _ _ _ middle.
 rewrite ResetEqual in Slot.
 case MiddleReset:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store middle)))in Slot;last discriminate Slot.
 case Gate:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))&&is_zero(Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))&&~~is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)))in Slot;last discriminate Slot.
 have[Both Consume]:=andP Gate. have[Reset Flush]:=andP Both.
 exact(conj Slot(conj MiddleReset(conj Reset(conj Flush(negbTE Consume))))).
Qed.
(* This consumer uses only the REAL WB-before RF induction hypothesis. Neither
   a relation over all runs nor a caller operand-value equality is supplied. *)
Theorem actual_three_view_operand choices cycle states tokens stores events previous inputs middle_inputs middle_states reference_inputs reference_states
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)middle_states reference_inputs reference_states)owner op:
 ledger_history choices cycle states tokens stores events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store dut)tokens))=Some owner ->
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 Store.acc 41539%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 7 op ->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)) ->
 ReferenceMscratchBranches.ReferenceMscratchBranches.reference_choice(ActualRegisterLane.ActualRegisterLane.lane_store reference)=CSRProofSupportMscratchSimulation.CSRProofSupportMscratchSimulation.reference_leaf op ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store middle))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state middle)) ->
 Store.acc 41541%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=Store.acc 20102%num(ActualRegisterLane.ActualRegisterLane.lane_store reference).
Proof.
 move=>Ledger EvalMiddle EvalReference Checker Class Operation Pattern Selected BeforeIH.
 have History:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin _ _ _ _ _ _ Ledger.
 have[Owner _]:=checker_gates choices cycle previous inputs states middle_inputs middle_states dut middle tokens owner Checker.
 have MiddleLedger:=ledger_next choices cycle previous inputs states middle_inputs middle_states tokens stores events dut middle Ledger EvalMiddle.
 have MiddleHistory:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin _ _ _ _ _ _ MiddleLedger.
 have[issue[ex1[wb1[ex2[wb2[At[Issue[Flags Source]]]]]]]]:=CSRProofSupportMscratchOperandTransport.CSRProofSupportMscratchOperandTransport.same_history_csr_operand choices cycle states tokens stores previous inputs dut owner History Owner.
 have[indexed[IndexAt[IndexIssue[Kind Index]]]]:=CSRProofSupportMscratchRegisterIndex.CSRProofSupportMscratchRegisterIndex.same_history_reference_issue_index choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states dut middle reference owner op History Owner Class Operation Pattern Selected.
 rewrite At in IndexAt. injection IndexAt as Equal. subst indexed.
 have[last[_[BoundEX _]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order _ _ _ _(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ History).
 have Keep:=EXFunctionHistory.EXFunctionHistory.record_issue_old cycle(ActualRegisterLane.ActualRegisterLane.lane_store dut)stores _ owner BoundEX Owner.
 have WBSlot:EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store dut)tokens)=Some owner.
 { have Slot:=Checker. change((if is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store middle))then EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store dut)tokens)else None)=Some owner)in Slot.
   case:(is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store middle)))in Slot;[exact Slot|discriminate Slot]. }
 have[lastM[_[_[BoundWB _]]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order _ _ _ _(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ MiddleHistory).
 have KeepWB:=EXFunctionHistory.EXFunctionHistory.record_issue_old cycle.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)(EXFunctionHistory.EXFunctionHistory.record_issue cycle(ActualRegisterLane.ActualRegisterLane.lane_store dut)stores) _ owner BoundWB WBSlot.
 have ReferenceAt:EXFunctionHistory.EXFunctionHistory.record_issue cycle.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)(EXFunctionHistory.EXFunctionHistory.record_issue cycle(ActualRegisterLane.ActualRegisterLane.lane_store dut)stores)owner=Some issue by rewrite KeepWB Keep.
 have Read:=RFPhaseDirectSelectedRead.RFPhaseDirectSelectedRead.selected_read_from_before choices cycle.+1 states middle_inputs middle_states reference_inputs reference_states _ _ _ MiddleLedger middle reference owner issue ex1 wb1 ex2 wb2 false EvalReference Checker ReferenceAt Flags Kind(Logic.eq_sym Index)BeforeIH.
 rewrite Source. exact Read.
Qed.
Print Assumptions checker_gates.
Print Assumptions actual_three_view_operand.
End CSRProofSupportMscratchLocalRegisterOperandAgreement.
