From NutProof Require IMCExceptionOrdinarySelectedRVCBitwiseWB.
From NutProof Require FrontendIMCLegalInstructionDomain.

From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTPMPIMCStrictRun RVCBitwiseSelectedWriteControls LoadSynchronizedReceiptExecution.
Module IMCExceptionOrdinaryRVCBitwiseSelectedControls.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Lemma checker_owner_from_ex k first second tokens owner:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k.+1 second(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k first tokens))=Some owner ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner.
Proof.
 cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token].
 case:(is_zero(Store.acc 7922%num second));last discriminate.
 case:(is_zero(Store.acc 1297%num first)&&is_zero(Store.acc 8320%num first)&&~~is_zero(Store.acc 8256%num first));last discriminate.
 exact(fun X=>X).
Qed.
Section Actual.
Context choices inputs initial current records
 (Execution:LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records).
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
Hypothesis Domain:(FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) /\
 is_zero(Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true).
Let dut:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current.
Let k:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current.
Let tokens:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current.
Let stores:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current.
Let states:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current.
Let previous:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current.
Let edge_inputs:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current.
Theorem selected_inherited_allowed middle_inputs middle_states reference_inputs reference_states
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)middle_states reference_inputs reference_states)owner op:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store dut)tokens))=Some owner ->
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported op=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 RFPhaseMixedMAllCAddiwTrace.RFPhaseMixedMAllCAddiwTrace.allowed k.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)(ActualRegisterLane.ActualRegisterLane.lane_store reference).
Proof.
 move=>Checker Supported Selected.
 have EX:=checker_owner_from_ex k(ActualRegisterLane.ActualRegisterLane.lane_store dut)(ActualRegisterLane.ActualRegisterLane.lane_store middle)tokens owner Checker.
 exact(@IMCExceptionOrdinarySelectedRVCBitwiseWB.IMCExceptionOrdinarySelectedRVCBitwiseWB.selected_inherited_allowed choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner op Supported EX Selected).
Qed.
Theorem selected_capture_clear middle_inputs middle_states reference_inputs reference_states
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)middle_states reference_inputs reference_states)owner op:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store dut)tokens))=Some owner ->
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported op=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 exists issue enqueue source,
 EXFunctionHistory.EXFunctionHistory.record_issue k.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)(EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store dut)stores)owner=Some issue /\
 enqueue<owner /\DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 is_zero(Store.acc 50659%num source)=true /\Store.acc 7879%num(ActualRegisterLane.ActualRegisterLane.lane_store middle)=from_nat 3 0.
Proof.
 move=>EvalMiddle EvalReference Checker Supported Selected.
 have EX:=checker_owner_from_ex k(ActualRegisterLane.ActualRegisterLane.lane_store dut)(ActualRegisterLane.ActualRegisterLane.lane_store middle)tokens owner Checker.
 have Normal:=@IMCExceptionOrdinarySelectedRVCBitwiseWB.IMCExceptionOrdinarySelectedRVCBitwiseWB.selected_wb_fu choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner op Supported EX Selected.
 have[events Ledger]:=DUTPMPIMCStrictRun.DUTPMPIMCStrictRun.strict_ledger choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records Execution.
 have Next:=ledger_next choices k previous edge_inputs states middle_inputs middle_states tokens stores events dut middle Ledger EvalMiddle.
 have[issue[enqueue[source[At[Earlier[Capture[FU Disabled]]]]]]]:=RVCBitwiseSelectedWriteControls.RVCBitwiseSelectedWriteControls.selected_controls choices k.+1 states middle_inputs middle_states reference_inputs reference_states(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store dut)tokens)(EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store dut)stores)_ Next middle reference owner op EvalReference Checker Supported Selected.
 rewrite Normal in FU.
 case Clear:(is_zero(Store.acc 50659%num source))in FU;last discriminate FU.
 exists issue,enqueue,source. exact(conj At(conj Earlier(conj Capture(conj Clear Normal)))).
Qed.
End Actual.
Print Assumptions checker_owner_from_ex.
Print Assumptions selected_inherited_allowed.
Print Assumptions selected_capture_clear.
End IMCExceptionOrdinaryRVCBitwiseSelectedControls.
