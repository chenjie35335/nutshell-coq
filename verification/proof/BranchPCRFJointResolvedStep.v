From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require AUIPCExactPCCompatibility BranchPCRFFrontierOwnerPC BranchThreeViewResolvedTarget ReferenceBranchNoExceptionPC JumpPCRFJointFrontier IMNoExceptionExecutionDomain.
Module BranchPCRFJointResolvedStep.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module H:=EXFunctionHistory.EXFunctionHistory.
Module J:=JumpPCRFJointFrontier.JumpPCRFJointFrontier.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Lemma add_low39 left right offset:
 low 39 left=low 39 right ->
 low 39(LoFirrtl.addB_ext left offset)=low 39(LoFirrtl.addB_ext right offset).
Proof.
 move=>Same. apply to_Zpos_inj_ss;first by rewrite !size_low.
 rewrite -(@to_Zpos_mod_pow2(LoFirrtl.addB_ext left offset)39)
 -(@to_Zpos_mod_pow2(LoFirrtl.addB_ext right offset)39)
 !LoFirrtl.to_Zpos_addB_ext.
 apply(proj2(AUIPCExactPCCompatibility.AUIPCExactPCCompatibility.add_mod_cancel
 (to_Zpos left)(to_Zpos right)(to_Zpos offset)(2^39)%Z ltac:(discriminate))).
 rewrite !(@to_Zpos_mod_pow2 _ 39)Same. reflexivity.
Qed.
(* A local simultaneous RF/PC induction step, not a whole-run assumption.
   The PC invariant is consumed at middle WB/NEXT, RF at the same state.
   Reset remains an actual alternative; no combinational target match is
   asserted on a resetting checker edge. *)
Theorem normal_branch_target choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states
 (dut:V.edge_view choices(F.Cycle cycle)previous inputs states)
 (middle:V.edge_view choices(F.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:V.edge_view choices(F.Cycle cycle.+2)middle_states reference_inputs reference_states)owner n:
 n<6 ->H.origin_history choices cycle states tokens stores ->
 R.eval_module choices(F.Cycle cycle.+1)1[::lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 R.eval_module choices(F.Cycle cycle.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 J.joint middle(T.advance_tokens cycle(A.lane_store dut)tokens) ->
 T.ex_token tokens=Some owner ->Store.acc 7967%num(A.lane_store dut)=from_nat 3 0 ->
 is_zero(Store.acc(ReferenceBranchSelection.ReferenceBranchSelection.guard n)(A.lane_store reference))=false ->
 D.reference_clear(A.lane_store reference) ->
 if is_zero(Store.acc 8902%num(A.lane_store reference))then
 low 39(Store.acc 41782%num(A.lane_store dut))=low 39(Store.acc 9699%num(C.next_registers(V.view_state reference)))else
 Store.acc 9699%num(C.next_registers(V.view_state reference))=ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 move=>Bound History EvalMiddle EvalReference[RF Frontier]Owner Unit Selected NoException.
 have PC:=BranchPCRFFrontierOwnerPC.BranchPCRFFrontierOwnerPC.actual_owner_pc choices cycle previous inputs states middle_inputs middle_states reference_inputs reference_states dut middle reference tokens owner n Bound Owner Frontier Selected.
 have Target:=BranchThreeViewResolvedTarget.BranchThreeViewResolvedTarget.actual_resolved_target choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states dut middle reference owner n Bound History EvalMiddle EvalReference RF Owner Unit Selected.
 have Next:=ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.next_no_exception reference n Bound Selected NoException.
 case Reset:(is_zero(Store.acc 8902%num(A.lane_store reference))).
 - rewrite Reset in Next. rewrite Target Next.
   case:(is_zero(Store.acc(ReferenceBranchActualComparison.ReferenceBranchActualComparison.taken_node n)(A.lane_store reference)));
   rewrite !(low_low _ (leqnn 39))(low_low _ (erefl true:39<=64));exact(add_low39 _ _ _ PC).
 - by rewrite Reset in Next.
Qed.
Print Assumptions normal_branch_target.
End BranchPCRFJointResolvedStep.
