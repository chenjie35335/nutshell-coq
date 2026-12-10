From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMActualInstructionDispatch IMDispatchWellformed IMNoExceptionSelectedArithmeticWB IMNoExceptionSelectedRegisterArithmeticWB IMNoExceptionSelectedImmediateArithmeticWB IMNoExceptionSelectedBaseAddWB IMNoExceptionSelectedBitwiseWB IMSelectedStructuralGPRCases IMSelectedSystemGPRCase LoadSynchronizedReceiptExecution.
Module IMKnownDispatchPolicy.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module Point:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module X:=IMActualInstructionDispatch.IMActualInstructionDispatch.
Module WF:=IMDispatchWellformed.IMDispatchWellformed.
Module M:=MInstructionFamilyDecode.MInstructionFamilyDecode.
Module B:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Module GPR:=RFPhaseMixedMAllCAddiwTrace.RFPhaseMixedMAllCAddiwTrace.
Module Struct:=IMSelectedStructuralGPRCases.IMSelectedStructuralGPRCases.
Module O:=IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.
Definition div_boundary(store:Store.t):Prop:=
 is_zero(Store.acc(ReferenceMInstructionFields.ReferenceMInstructionFields.guard M.OpDIV)store)=false ->
 Store.acc 15936%num store=from_nat 5 0 \/ReferenceDIVOverflowCompatibility.ReferenceDIVOverflowCompatibility.exceptional_pair(Store.acc 20102%num store)(Store.acc 22466%num store)=false.
Definition pending(code:X.dispatch):bool:=match code with X.DLoad _|X.DPC _=>true|_=>false end.
Lemma structural_allowed k before after:Struct.cases after ->GPR.allowed k before after.
Proof.
 move=>[[n[Bound Selected]]|[Fence|Store]].
 - exact(Struct.branches_allowed k before after n Bound Selected).
 - exact(Struct.fence_allowed k before after Fence).
 - do 38 left. right;right;right;right;left. exact Store.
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

Theorem dispatch_allowed middle_inputs middle_states reference_inputs reference_states
 (middle:V.edge_view choices(F.Cycle k.+1)states middle_inputs middle_states)
 (reference:V.edge_view choices(F.Cycle k.+2)middle_states reference_inputs reference_states)owner row code:
 T.ex_token tokens=Some owner ->List.In(row,code)X.catalogue ->is_zero(Store.acc(X.guard code)(A.lane_store reference))=false ->
 D.reference_clear(A.lane_store reference) ->is_zero(Store.acc 8902%num(A.lane_store reference))=true ->div_boundary(A.lane_store reference) ->
 GPR.allowed k.+1(A.lane_store middle)(A.lane_store reference) \/pending code=true.
Proof.
 move=>Slot Entry Selected NoException RefReset DivBoundary.
 have Wellformed:=WF.entry row code Entry.
 destruct code as [op | op | op | op | op | op | n | n | | n | n | n].

 - left. apply(@O.m_selected_policy choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner op Slot Selected).
   destruct op;try(right;move=>Same;discriminate Same).
   have[Zero|Pair]:=DivBoundary Selected;[left;exact Zero|right;move=>_;exact Pair].
 - left. exact(@O.word_add_selected_policy choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner op Slot Selected).
 - left. exact(@IMNoExceptionSelectedRegisterArithmeticWB.IMNoExceptionSelectedRegisterArithmeticWB.selected_allowed choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner op Slot Selected).
 - left. exact(@IMNoExceptionSelectedImmediateArithmeticWB.IMNoExceptionSelectedImmediateArithmeticWB.selected_allowed choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner op Slot Selected).
 - left. exact(@IMNoExceptionSelectedBaseAddWB.IMNoExceptionSelectedBaseAddWB.selected_allowed choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner op Slot Selected NoException RefReset).
 - left. exact(@IMNoExceptionSelectedBitwiseWB.IMNoExceptionSelectedBitwiseWB.selected_allowed choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner op Wellformed Slot Selected).
 - left. apply(Struct.branches_allowed k.+1(A.lane_store middle)(A.lane_store reference)n Wellformed).
   destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Wellformed;exact Selected.
 - left. apply structural_allowed.
   destruct n as[|[|[|[|n]]]];try discriminate Wellformed.
   + exact(Struct.actual_cases reference B.row_30795 ltac:(unfold Struct.structural_rows;do 7 right;left;reflexivity)Selected).
   + exact(Struct.actual_cases reference B.row_30547 ltac:(unfold Struct.structural_rows;do 8 right;left;reflexivity)Selected).
   + exact(Struct.actual_cases reference B.row_30298 ltac:(unfold Struct.structural_rows;do 9 right;left;reflexivity)Selected).
   + exact(Struct.actual_cases reference B.row_28098 ltac:(unfold Struct.structural_rows;do 10 right;left;reflexivity)Selected).
 - left. apply structural_allowed.
   exact(Struct.actual_cases reference B.row_30269 ltac:(unfold Struct.structural_rows;do 6 right;left;reflexivity)Selected).
 - right. reflexivity.
 - right. reflexivity.
 - left. destruct n as[|[|n]];try discriminate Wellformed.
   + exact(IMSelectedSystemGPRCase.IMSelectedSystemGPRCase.selected_allowed reference k.+1(A.lane_store middle)false Selected).
   + exact(IMSelectedSystemGPRCase.IMSelectedSystemGPRCase.selected_allowed reference k.+1(A.lane_store middle)true Selected).
Qed.
End Actual.
Print Assumptions dispatch_allowed.
End IMKnownDispatchPolicy.
