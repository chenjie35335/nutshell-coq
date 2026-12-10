From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCExpectedCursorQuietStep ReferenceArchitecturalPCInitial ReferenceArchitecturalPCBindings ReferenceArchitecturalPCStep EXWBCheckerTokenHistory CheckerValidInitialization ActualReferenceReset ReferencePCExactNextPriority.
Module IMPCExpectedCursorInitial.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module Quiet:=IMPCExpectedCursorQuietStep.IMPCExpectedCursorQuietStep.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module B:=ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.
Module PC:=ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids TE.vtyp.
Theorem actual_first choices reset_inputs initial inputs states
 (view:V.edge_view choices(F.Cycle 0)initial inputs states):
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 R.eval_module choices(F.Cycle 0)1[::lo_module_0]0%num[::]initial inputs false=Some states ->
 E.reference_match choices
 (P.point_of view EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]None None None)
 (E.initial_shadow(A.lane_store view)).1.
Proof.
 move=>Init Eval.
 have[root[Root Zero]]:=ReferenceArchitecturalPCInitial.ReferenceArchitecturalPCInitial.initialized_pc_zero choices reset_inputs initial Init.
 have Carry:=A.lane_current_carry view 9699%num 64 8903%num B.decl_prefix B.decl_suffix root Root B.decl_split B.decl_after B.pending_frame.
 have Current:Store.acc 14718%num(A.lane_store view)=zeros 64.
 { rewrite(PC.actual_pc view)Carry Zero low_zeros. reflexivity. }
 have Checker:=CheckerValidInitialization.CheckerValidInitialization.first_edge_reference_valid_zero choices reset_inputs initial(F.Cycle 0)inputs states view Init.
 have Empty:is_zero(Store.acc 9772%num(A.lane_store view))=true.
 { rewrite Checker. reflexivity. }
 unfold E.reference_match. cbn[P.point_of P.actual].
 rewrite(ReferencePCExactNextPriority.ReferencePCExactNextPriority.actual_next_priority view)
  (ActualReferenceReset.ActualReferenceReset.reference_reset_equal view).
 unfold E.initial_shadow;cbn[fst].
 case Reset:(is_zero(Store.acc 1297%num(A.lane_store view))).
 - by rewrite Empty Current !low_zeros.
 - exact Quiet.reset_representation.
Qed.
Print Assumptions actual_first.
End IMPCExpectedCursorInitial.
