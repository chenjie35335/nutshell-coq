From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCExpectedCursorQuietStep ReferenceArchitecturalPCInitial ReferenceArchitecturalPCBindings ReferenceArchitecturalPCStep EXWBCheckerTokenHistory CheckerValidInitialization ActualReferenceReset ReferencePCExactNextPriority.
Module IMCPCExpectedCursorInitial.











Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids TE.vtyp.
Theorem actual_first choices reset_inputs initial inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle 0)initial inputs states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle 0)1[::lo_module_0]0%num[::]initial inputs false=Some states ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reference_match choices
 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]None None None)
 (IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.initial_shadow(ActualRegisterLane.ActualRegisterLane.lane_store view)).1.
Proof.
 move=>Init Eval.
 have[root[Root Zero]]:=ReferenceArchitecturalPCInitial.ReferenceArchitecturalPCInitial.initialized_pc_zero choices reset_inputs initial Init.
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view 9699%num 64 8903%num ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.decl_prefix ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.decl_suffix root Root ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.decl_split ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.decl_after ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.pending_frame.
 have Current:Store.acc 14718%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
 { rewrite(ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.actual_pc view)Carry Zero low_zeros. reflexivity. }
 have Checker:=CheckerValidInitialization.CheckerValidInitialization.first_edge_reference_valid_zero choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)inputs states view Init.
 have Empty:is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite Checker. reflexivity. }
 unfold IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reference_match. cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual].
 rewrite(ReferencePCExactNextPriority.ReferencePCExactNextPriority.actual_next_priority view)
  (ActualReferenceReset.ActualReferenceReset.reference_reset_equal view).
 unfold IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.initial_shadow;cbn[fst].
 case Reset:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Empty Current !low_zeros.
 - exact IMCPCExpectedCursorQuietStep.IMCPCExpectedCursorQuietStep.reset_representation.
Qed.
Print Assumptions actual_first.
End IMCPCExpectedCursorInitial.
