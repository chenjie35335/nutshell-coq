From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMNoExceptionArithmeticFU LoadSynchronizedReceiptExecution EXFunctionPacketOrigin EXFunctionJointHistory EXFunctionHistoryRaw EXMemoryPendingFlowExecution EXMemoryRequestPipelineOwner ReferenceMInstructionThreeViews ReferenceMInstructionFields WordAddCaptureCausality CSRResetBubbles MscratchPhaseControl WBUControlFields RFPhaseMixedMAllCAddiwTrace WordAddCausalMixedStep MInstructionCausalMixedStep.
From NutProof Require IMNoExceptionSelectedArithmeticWB IMImmediateArithmeticCapture IMImmediateArithmeticReferenceViews IMNoExceptionImmediateArithmeticFU.

Module IMNoExceptionSelectedImmediateArithmeticWB.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module Point:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module I:=IMImmediateArithmeticCapture.IMImmediateArithmeticCapture.
Module O:=IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.
Module FU:=IMNoExceptionImmediateArithmeticFU.IMNoExceptionImmediateArithmeticFU.
Module Legacy:=RFPhaseMixedMAllCAddiwTrace.RFPhaseMixedMAllCAddiwTrace.
Lemma selected_policy k before after op:
 is_zero(Store.acc(I.guard op)after)=false ->Store.acc 7879%num before=from_nat 3 0 ->Legacy.allowed k before after.
Proof. destruct op;move=>Selected Normal.
 - do 36 left;right;exact(conj Selected Normal).
 - do 29 left;right;exists true;exact(conj Selected Normal).
 - do 29 left;right;exists false;exact(conj Selected Normal).
 - do 32 left;right;split;[left;exact Selected|exact Normal].
 - do 32 left;right;split;[right;left;exact Selected|exact Normal].
 - do 32 left;right;split;[right;right;exact Selected|exact Normal].
 - do 11 left;right;exact(conj Selected Normal).
 - do 10 left;right;exact(conj Selected Normal).
 - do 9 left;right;exact(conj Selected Normal).
Qed.
Section Actual.
Context choices inputs initial current records
 (Execution:S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records).
Hypothesis Init:R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
Hypothesis Domain:D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
Let dut:=Point.actual choices current.
Let k:=Point.cycle choices current.
Let tokens:=Point.tokens choices current.
Let stores:=Point.stores choices current.
Let states:=Point.states choices current.
Let previous:=Point.previous choices current.
Let edge_inputs:=Point.inputs choices current.
Theorem selected_wb_fu middle_inputs middle_states reference_inputs reference_states
 (middle:V.edge_view choices(F.Cycle k.+1)states middle_inputs middle_states)
 (reference:V.edge_view choices(F.Cycle k.+2)middle_states reference_inputs reference_states)owner op:
 T.ex_token tokens=Some owner ->is_zero(Store.acc(I.guard op)(A.lane_store reference))=false ->Store.acc 7879%num(A.lane_store middle)=from_nat 3 0.
Proof.
 move=>Slot Selected.
 have Origin:=@O.actual_origin choices inputs initial current records Execution.
 have Trace:=@O.actual_trace choices inputs initial current records Execution.
 have Valid:=I.active_fields reference op Selected.
 have[Reset[Flush Consume]]:=@O.selected_gates choices current middle_inputs middle_states reference_inputs reference_states middle reference Valid.
 have[issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store choices k states tokens stores Origin owner Slot.
 have Pattern:=IMImmediateArithmeticReferenceViews.IMImmediateArithmeticReferenceViews.selected_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference op Selected.
 have Word:=@O.owner_word choices inputs initial current records Execution owner issue Slot At.
 rewrite Word in Pattern. apply(proj1(I.pattern_fit op _))in Pattern.
 have Normal:=FU.normal_fu Q.LoadQueue choices inputs initial k states tokens stores(Point.entry choices current)(Point.labels choices current)(Point.cache choices current)(Point.query choices current)(Point.output choices current)previous edge_inputs dut owner issue Init Domain Trace Slot At Reset Flush op Pattern.
 have[Captured _]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(F.Cycle k)(F.Cycle k.+1)previous edge_inputs states middle_inputs middle_states dut middle Consume.
 rewrite Captured Normal. reflexivity.
Qed.
Theorem selected_allowed middle_inputs middle_states reference_inputs reference_states
 (middle:V.edge_view choices(F.Cycle k.+1)states middle_inputs middle_states)
 (reference:V.edge_view choices(F.Cycle k.+2)middle_states reference_inputs reference_states)owner op:
 T.ex_token tokens=Some owner ->is_zero(Store.acc(I.guard op)(A.lane_store reference))=false ->Legacy.allowed k.+1(A.lane_store middle)(A.lane_store reference).
Proof.
 move=>Slot Selected.
 exact(selected_policy k.+1(A.lane_store middle)(A.lane_store reference)op Selected(selected_wb_fu middle_inputs middle_states reference_inputs reference_states middle reference owner op Slot Selected)).
Qed.
End Actual.
Print Assumptions selected_allowed.
End IMNoExceptionSelectedImmediateArithmeticWB.
