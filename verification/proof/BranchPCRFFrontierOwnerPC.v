From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require JumpPCRFJointFrontier ReferenceBranchInstructionFields CSRResetBubbles MscratchPhaseControl PCPipelineObservation PCWidthObservation BranchALUInputSources ParameterizedRFTransitionCone.
Module BranchPCRFFrontierOwnerPC.







Lemma extension_low word:
 low 39(CommitPCContract.CommitPCContract.pc_sign_extension39(LoCircuit.LoCircuit.fit(Fuint 39)word))=low 39 word.
Proof.
 have Width:size(LoCircuit.LoCircuit.fit(Fuint 39)word)= 39 by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 rewrite(PCWidthObservation.PCWidthObservation.actual_extension_is_sext _ Width) /sext.
 rewrite(@low_size_cat 39 _ _ Width)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. reflexivity.
Qed.
(* Frontier is the genuine pre-state joint induction component at WB/NEXT;
   it is not a new execution-domain premise. Selection recovers the physical
   consume and reset gates, so no caller capture/consume/PC equality is used. *)
Theorem actual_owner_pc choices cycle previous inputs states middle_inputs middle_states reference_inputs reference_states
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)middle_states reference_inputs reference_states)
 tokens owner n:
 n<6 ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 JumpPCRFJointFrontier.JumpPCRFJointFrontier.frontier middle(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store dut)tokens) ->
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
 have PCMatch:=JumpPCRFJointFrontier.JumpPCRFJointFrontier.consume_pc choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)states middle_inputs middle_states reference_inputs reference_states
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store dut)tokens)owner middle reference Frontier Slot.
 have Low:=f_equal(low 39)PCMatch.
 rewrite !(low_low _ (erefl true:39<=64))in Low.
 rewrite(PCPipelineObservation.PCPipelineObservation.ex_pc_to_checker_three_views choices _ _ _ _ _ _ _ _ _ _ dut middle reference Capture)extension_low in Low.
 rewrite(BranchALUInputSources.BranchALUInputSources.pc dut)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (leqnn 39)).
 exact Low.
Qed.
Print Assumptions actual_owner_pc.
End BranchPCRFFrontierOwnerPC.
