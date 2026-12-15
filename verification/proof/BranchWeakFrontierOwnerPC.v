From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require IMWeakPCFrontier ReferenceBranchInstructionFields CSRResetBubbles MscratchPhaseControl PCPipelineObservation BranchALUInputSources ParameterizedRFTransitionCone.
Module BranchWeakFrontierOwnerPC.







(* Frontier is the genuine pre-state joint induction component at WB/NEXT;
   it is not a new execution-domain premise. Selection recovers the physical
   consume and reset gates, so no caller capture/consume/PC equality is used. *)
Theorem actual_owner_pc choices cycle previous inputs states middle_inputs middle_states reference_inputs reference_states
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)middle_states reference_inputs reference_states)
 tokens owner n:
 n<6 ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 IMWeakPCFrontier.IMWeakPCFrontier.low_frontier middle(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store dut)tokens) ->
 is_zero(Store.acc(ReferenceBranchSelection.ReferenceBranchSelection.guard n)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 low 39(Store.acc 41614%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))=low 39(Store.acc 14718%num(ActualRegisterLane.ActualRegisterLane.lane_store reference)).
Proof.
 move=>Bound Owner Frontier Selected.
 have[Valid _]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction reference n Bound Selected.
 have Formula:=CSRResetBubbles.CSRResetBubbles.checker_valid_three_views choices _ _ _ _ _ _ _ _ _ _ dut middle reference.
 have Gates:is_zero(Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store middle)) &&
 (is_zero(Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)) && is_zero(Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)) && ~~is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)))=true.
 { case Test:(is_zero(Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store middle)) &&
   (is_zero(Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)) && is_zero(Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)) && ~~is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))));first reflexivity.
   rewrite Test in Formula. rewrite Formula in Valid. discriminate Valid. }
 move/andP:Gates=>[MiddleReset Rest]. move/andP:Rest=>[Both Consume]. move/andP:Both=>[DutReset Flush].
 have DReset:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))=true by rewrite -(MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal dut).
 have Slot:EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store dut)tokens)=Some owner.
 { cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]. by rewrite DReset Flush Consume Owner. }
 have Capture:is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))=false.
 { by case E:(is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)))in Consume. }
 have Match:=Frontier owner Slot.
 have Carry:=IMWeakPCFrontier.IMWeakPCFrontier.reference_carry choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)states middle_inputs middle_states reference_inputs reference_states middle reference.
 have LowReference:low 39(Store.acc 14718%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=low 39(Store.acc 9699%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state middle))).
 { by rewrite Carry(low_low _ (erefl true:39<=64)). }
 rewrite(PCPipelineObservation.PCPipelineObservation.ex_pc_to_wb_two_views choices(LoFormalExpr.LoFormalExpr.Cycle cycle)(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)previous inputs states middle_inputs middle_states dut middle Capture)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (leqnn 39))in Match.
 rewrite(BranchALUInputSources.BranchALUInputSources.pc dut)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (leqnn 39)).
 exact(Logic.eq_trans Match(Logic.eq_sym LowReference)).
Qed.
Print Assumptions actual_owner_pc.
End BranchWeakFrontierOwnerPC.
