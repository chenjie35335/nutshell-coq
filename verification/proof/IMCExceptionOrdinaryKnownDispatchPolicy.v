From NutProof Require IMCExceptionOrdinaryMSelectedPolicy IMCExceptionOrdinarySelectedArithmeticWB IMCExceptionOrdinarySelectedBaseAddWB IMCExceptionOrdinarySelectedBitwiseWB IMCExceptionOrdinarySelectedImmediateArithmeticWB IMCExceptionOrdinarySelectedRegisterArithmeticWB.
From NutProof Require FrontendIMCLegalInstructionDomain.

From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMActualInstructionDispatch IMDispatchWellformed IMSelectedStructuralGPRCases IMSelectedSystemGPRCase LoadSynchronizedReceiptExecution.
Module IMCExceptionOrdinaryKnownDispatchPolicy.
Definition div_boundary(store:Store.t):Prop:=
 is_zero(Store.acc(ReferenceMInstructionFields.ReferenceMInstructionFields.guard MInstructionFamilyDecode.MInstructionFamilyDecode.OpDIV)store)=false ->
 Store.acc 15936%num store=from_nat 5 0 \/ReferenceDIVOverflowCompatibility.ReferenceDIVOverflowCompatibility.exceptional_pair(Store.acc 20102%num store)(Store.acc 22466%num store)=false.
Definition pending(code:IMActualInstructionDispatch.IMActualInstructionDispatch.dispatch):bool:=match code with IMActualInstructionDispatch.IMActualInstructionDispatch.DLoad _|IMActualInstructionDispatch.IMActualInstructionDispatch.DPC _=>true|_=>false end.
Lemma structural_allowed k before after:IMSelectedStructuralGPRCases.IMSelectedStructuralGPRCases.cases after ->RFPhaseMixedMAllCAddiwTrace.RFPhaseMixedMAllCAddiwTrace.allowed k before after.
Proof.
 move=>[[n[Bound Selected]]|[Fence|Store]].
 - exact(IMSelectedStructuralGPRCases.IMSelectedStructuralGPRCases.branches_allowed k before after n Bound Selected).
 - exact(IMSelectedStructuralGPRCases.IMSelectedStructuralGPRCases.fence_allowed k before after Fence).
 - do 38 left. right;right;right;right;left. exact Store.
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

Theorem dispatch_allowed middle_inputs middle_states reference_inputs reference_states
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)middle_states reference_inputs reference_states)owner row code:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->List.In(row,code)IMActualInstructionDispatch.IMActualInstructionDispatch.catalogue ->is_zero(Store.acc(IMActualInstructionDispatch.IMActualInstructionDispatch.guard code)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 (is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=true ->is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->is_zero(Store.acc 14810%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=true) ->is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=true ->div_boundary(ActualRegisterLane.ActualRegisterLane.lane_store reference) ->
 RFPhaseMixedMAllCAddiwTrace.RFPhaseMixedMAllCAddiwTrace.allowed k.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)(ActualRegisterLane.ActualRegisterLane.lane_store reference) \/pending code=true.
Proof.
 move=>Slot Entry Selected NoException RefReset DivBoundary.
 have Wellformed:=IMDispatchWellformed.IMDispatchWellformed.entry row code Entry.
 destruct code as [op | op | op | op | op | op | n | n | | n | n | n].

 - left. apply(@IMCExceptionOrdinaryMSelectedPolicy.IMCExceptionOrdinaryMSelectedPolicy.m_selected_policy choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner op Slot Selected).
   destruct op;try(right;move=>Same;discriminate Same).
   have[Zero|Pair]:=DivBoundary Selected;[left;exact Zero|right;move=>_;exact Pair].
 - left. exact(@IMCExceptionOrdinarySelectedArithmeticWB.IMCExceptionOrdinarySelectedArithmeticWB.word_add_selected_policy choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner op Slot Selected).
 - left. exact(@IMCExceptionOrdinarySelectedRegisterArithmeticWB.IMCExceptionOrdinarySelectedRegisterArithmeticWB.selected_allowed choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner op Slot Selected).
 - left. exact(@IMCExceptionOrdinarySelectedImmediateArithmeticWB.IMCExceptionOrdinarySelectedImmediateArithmeticWB.selected_allowed choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner op Slot Selected).
 - left. exact(@IMCExceptionOrdinarySelectedBaseAddWB.IMCExceptionOrdinarySelectedBaseAddWB.selected_allowed choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner op Slot Selected NoException RefReset).
 - left. exact(@IMCExceptionOrdinarySelectedBitwiseWB.IMCExceptionOrdinarySelectedBitwiseWB.selected_allowed choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner op Wellformed Slot Selected).
 - left. apply(IMSelectedStructuralGPRCases.IMSelectedStructuralGPRCases.branches_allowed k.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)(ActualRegisterLane.ActualRegisterLane.lane_store reference)n Wellformed).
   destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Wellformed;exact Selected.
 - left. apply structural_allowed.
   destruct n as[|[|[|[|n]]]];try discriminate Wellformed.
   + exact(IMSelectedStructuralGPRCases.IMSelectedStructuralGPRCases.actual_cases reference ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30795 ltac:(unfold IMSelectedStructuralGPRCases.IMSelectedStructuralGPRCases.structural_rows;do 7 right;left;reflexivity)Selected).
   + exact(IMSelectedStructuralGPRCases.IMSelectedStructuralGPRCases.actual_cases reference ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30547 ltac:(unfold IMSelectedStructuralGPRCases.IMSelectedStructuralGPRCases.structural_rows;do 8 right;left;reflexivity)Selected).
   + exact(IMSelectedStructuralGPRCases.IMSelectedStructuralGPRCases.actual_cases reference ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30298 ltac:(unfold IMSelectedStructuralGPRCases.IMSelectedStructuralGPRCases.structural_rows;do 9 right;left;reflexivity)Selected).
   + exact(IMSelectedStructuralGPRCases.IMSelectedStructuralGPRCases.actual_cases reference ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28098 ltac:(unfold IMSelectedStructuralGPRCases.IMSelectedStructuralGPRCases.structural_rows;do 10 right;left;reflexivity)Selected).
 - left. apply structural_allowed.
   exact(IMSelectedStructuralGPRCases.IMSelectedStructuralGPRCases.actual_cases reference ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30269 ltac:(unfold IMSelectedStructuralGPRCases.IMSelectedStructuralGPRCases.structural_rows;do 6 right;left;reflexivity)Selected).
 - right. reflexivity.
 - right. reflexivity.
 - left. destruct n as[|[|n]];try discriminate Wellformed.
   + exact(IMSelectedSystemGPRCase.IMSelectedSystemGPRCase.selected_allowed reference k.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)false Selected).
   + exact(IMSelectedSystemGPRCase.IMSelectedSystemGPRCase.selected_allowed reference k.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)true Selected).
Qed.
End Actual.
End IMCExceptionOrdinaryKnownDispatchPolicy.
