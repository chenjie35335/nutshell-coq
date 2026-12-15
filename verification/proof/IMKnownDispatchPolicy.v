From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMActualInstructionDispatch IMDispatchWellformed IMNoExceptionSelectedArithmeticWB IMNoExceptionSelectedRegisterArithmeticWB IMNoExceptionSelectedImmediateArithmeticWB IMNoExceptionSelectedBaseAddWB IMNoExceptionSelectedBitwiseWB IMSelectedStructuralGPRCases IMSelectedSystemGPRCase LoadSynchronizedReceiptExecution.
Module IMKnownDispatchPolicy.
















Definition div_boundary(store:Store.t):Prop:=
 is_zero(Store.acc(ReferenceMInstructionFields.ReferenceMInstructionFields.guard NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.OpDIV)store)=false ->
 Store.acc 15936%num store=from_nat 5 0 \/ReferenceDIVOverflowCompatibility.ReferenceDIVOverflowCompatibility.exceptional_pair(Store.acc 20102%num store)(Store.acc 22466%num store)=false.
Definition pending(code:NutProof.IMActualInstructionDispatch.IMActualInstructionDispatch.dispatch):bool:=match code with NutProof.IMActualInstructionDispatch.IMActualInstructionDispatch.DLoad _|NutProof.IMActualInstructionDispatch.IMActualInstructionDispatch.DPC _=>true|_=>false end.
Lemma structural_allowed k before after:NutProof.IMSelectedStructuralGPRCases.IMSelectedStructuralGPRCases.cases after ->NutProof.RFPhaseMixedMAllCAddiwTrace.RFPhaseMixedMAllCAddiwTrace.allowed k before after.
Proof.
 move=>[[n[Bound Selected]]|[Fence|Store]].
 - exact(NutProof.IMSelectedStructuralGPRCases.IMSelectedStructuralGPRCases.branches_allowed k before after n Bound Selected).
 - exact(NutProof.IMSelectedStructuralGPRCases.IMSelectedStructuralGPRCases.fence_allowed k before after Fence).
 - do 38 left. right;right;right;right;left. exact Store.
Qed.

Section Actual.
Context choices inputs initial current records
 (Execution:NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records).
Hypothesis Init:firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
Hypothesis Domain:NutProof.IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
Let dut:=NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current.
Let k:=NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current.
Let tokens:=NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current.
Let stores:=NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current.
Let states:=NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current.
Let previous:=NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current.
Let edge_inputs:=NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current.

Theorem dispatch_allowed middle_inputs middle_states reference_inputs reference_states
 (middle:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)states middle_inputs middle_states)
 (reference:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+2)middle_states reference_inputs reference_states)owner row code:
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->List.In(row,code)NutProof.IMActualInstructionDispatch.IMActualInstructionDispatch.catalogue ->is_zero(Store.acc(NutProof.IMActualInstructionDispatch.IMActualInstructionDispatch.guard code)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 NutProof.IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.reference_clear(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference) ->is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference))=true ->div_boundary(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference) ->
 NutProof.RFPhaseMixedMAllCAddiwTrace.RFPhaseMixedMAllCAddiwTrace.allowed k.+1(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store middle)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference) \/pending code=true.
Proof.
 move=>Slot Entry Selected NoException RefReset DivBoundary.
 have Wellformed:=NutProof.IMDispatchWellformed.IMDispatchWellformed.entry row code Entry.
 destruct code as [op | op | op | op | op | op | n | n | | n | n | n].

 - left. apply(@NutProof.IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.m_selected_policy choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner op Slot Selected).
   destruct op;try(right;move=>Same;discriminate Same).
   have[Zero|Pair]:=DivBoundary Selected;[left;exact Zero|right;move=>_;exact Pair].
 - left. exact(@NutProof.IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.word_add_selected_policy choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner op Slot Selected).
 - left. exact(@IMNoExceptionSelectedRegisterArithmeticWB.IMNoExceptionSelectedRegisterArithmeticWB.selected_allowed choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner op Slot Selected).
 - left. exact(@IMNoExceptionSelectedImmediateArithmeticWB.IMNoExceptionSelectedImmediateArithmeticWB.selected_allowed choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner op Slot Selected).
 - left. exact(@IMNoExceptionSelectedBaseAddWB.IMNoExceptionSelectedBaseAddWB.selected_allowed choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner op Slot Selected NoException RefReset).
 - left. exact(@IMNoExceptionSelectedBitwiseWB.IMNoExceptionSelectedBitwiseWB.selected_allowed choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner op Wellformed Slot Selected).
 - left. apply(NutProof.IMSelectedStructuralGPRCases.IMSelectedStructuralGPRCases.branches_allowed k.+1(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store middle)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference)n Wellformed).
   destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Wellformed;exact Selected.
 - left. apply structural_allowed.
   destruct n as[|[|[|[|n]]]];try discriminate Wellformed.
   + exact(NutProof.IMSelectedStructuralGPRCases.IMSelectedStructuralGPRCases.actual_cases reference NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30795 ltac:(unfold NutProof.IMSelectedStructuralGPRCases.IMSelectedStructuralGPRCases.structural_rows;do 7 right;left;reflexivity)Selected).
   + exact(NutProof.IMSelectedStructuralGPRCases.IMSelectedStructuralGPRCases.actual_cases reference NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30547 ltac:(unfold NutProof.IMSelectedStructuralGPRCases.IMSelectedStructuralGPRCases.structural_rows;do 8 right;left;reflexivity)Selected).
   + exact(NutProof.IMSelectedStructuralGPRCases.IMSelectedStructuralGPRCases.actual_cases reference NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30298 ltac:(unfold NutProof.IMSelectedStructuralGPRCases.IMSelectedStructuralGPRCases.structural_rows;do 9 right;left;reflexivity)Selected).
   + exact(NutProof.IMSelectedStructuralGPRCases.IMSelectedStructuralGPRCases.actual_cases reference NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28098 ltac:(unfold NutProof.IMSelectedStructuralGPRCases.IMSelectedStructuralGPRCases.structural_rows;do 10 right;left;reflexivity)Selected).
 - left. apply structural_allowed.
   exact(NutProof.IMSelectedStructuralGPRCases.IMSelectedStructuralGPRCases.actual_cases reference NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30269 ltac:(unfold NutProof.IMSelectedStructuralGPRCases.IMSelectedStructuralGPRCases.structural_rows;do 6 right;left;reflexivity)Selected).
 - right. reflexivity.
 - right. reflexivity.
 - left. destruct n as[|[|n]];try discriminate Wellformed.
   + exact(IMSelectedSystemGPRCase.IMSelectedSystemGPRCase.selected_allowed reference k.+1(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store middle)false Selected).
   + exact(IMSelectedSystemGPRCase.IMSelectedSystemGPRCase.selected_allowed reference k.+1(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store middle)true Selected).
Qed.
End Actual.
End IMKnownDispatchPolicy.
