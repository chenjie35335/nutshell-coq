From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require JumpPCRFJointFrontier ReferenceBranchInstructionFields CSRResetBubbles MscratchPhaseControl PCPipelineObservation PCWidthObservation BranchALUInputSources ParameterizedRFTransitionCone.
Module BranchPCRFFrontierOwnerPC.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module J:=JumpPCRFJointFrontier.JumpPCRFJointFrontier.
Lemma extension_low word:
 low 39(CommitPCContract.CommitPCContract.pc_sign_extension39(C.fit(Fuint 39)word))=low 39 word.
Proof.
 have Width:size(C.fit(Fuint 39)word)= 39 by rewrite P.fit_uint_low size_low.
 rewrite(PCWidthObservation.PCWidthObservation.actual_extension_is_sext _ Width) /sext.
 rewrite(@low_size_cat 39 _ _ Width)P.fit_uint_low. reflexivity.
Qed.
(* Frontier is the genuine pre-state joint induction component at WB/NEXT;
   it is not a new execution-domain premise. Selection recovers the physical
   consume and reset gates, so no caller capture/consume/PC equality is used. *)
Theorem actual_owner_pc choices cycle previous inputs states middle_inputs middle_states reference_inputs reference_states
 (dut:V.edge_view choices(F.Cycle cycle)previous inputs states)
 (middle:V.edge_view choices(F.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:V.edge_view choices(F.Cycle cycle.+2)middle_states reference_inputs reference_states)
 tokens owner n:
 n<6 ->T.ex_token tokens=Some owner ->
 J.frontier middle(T.advance_tokens cycle(A.lane_store dut)tokens) ->
 is_zero(Store.acc(ReferenceBranchSelection.ReferenceBranchSelection.guard n)(A.lane_store reference))=false ->
 low 39(Store.acc 41614%num(A.lane_store dut))=low 39(Store.acc 14718%num(A.lane_store reference)).
Proof.
 move=>Bound Owner Frontier Selected.
 have[Valid _]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction reference n Bound Selected.
 have Formula:=CSRResetBubbles.CSRResetBubbles.checker_valid_three_views choices _ _ _ _ _ _ _ _ _ _ dut middle reference.
 have Gates:is_zero(Store.acc 41544%num(A.lane_store middle)) &&
 (is_zero(Store.acc 41544%num(A.lane_store dut)) && is_zero(Store.acc 8320%num(A.lane_store dut)) && ~~is_zero(Store.acc 8256%num(A.lane_store dut)))=true.
 { case Test:(is_zero(Store.acc 41544%num(A.lane_store middle)) &&
   (is_zero(Store.acc 41544%num(A.lane_store dut)) && is_zero(Store.acc 8320%num(A.lane_store dut)) && ~~is_zero(Store.acc 8256%num(A.lane_store dut))));first reflexivity.
   rewrite Test in Formula. rewrite Formula in Valid. discriminate Valid. }
 move/andP:Gates=>[MiddleReset Rest]. move/andP:Rest=>[Both Consume]. move/andP:Both=>[DutReset Flush].
 have DReset:is_zero(Store.acc 1297%num(A.lane_store dut))=true by rewrite -(MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal dut).
 have Slot:T.wb_token(T.advance_tokens cycle(A.lane_store dut)tokens)=Some owner.
 { cbn[T.advance_tokens T.wb_token]. by rewrite DReset Flush Consume Owner. }
 have Capture:is_zero(Store.acc 8256%num(A.lane_store dut))=false.
 { by case E:(is_zero(Store.acc 8256%num(A.lane_store dut)))in Consume. }
 have PCMatch:=J.consume_pc choices(F.Cycle cycle.+1)(F.Cycle cycle.+2)states middle_inputs middle_states reference_inputs reference_states
 (T.advance_tokens cycle(A.lane_store dut)tokens)owner middle reference Frontier Slot.
 have Low:=f_equal(low 39)PCMatch.
 rewrite !(low_low _ (erefl true:39<=64))in Low.
 rewrite(PCPipelineObservation.PCPipelineObservation.ex_pc_to_checker_three_views choices _ _ _ _ _ _ _ _ _ _ dut middle reference Capture)extension_low in Low.
 rewrite(BranchALUInputSources.BranchALUInputSources.pc dut)P.fit_uint_low(low_low _ (leqnn 39)).
 exact Low.
Qed.
Print Assumptions actual_owner_pc.
End BranchPCRFFrontierOwnerPC.
