From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryReportExecutionAncestor DUTIBFStateInitialization DUTIBFStateBindings.
Module IMCPCInitialFrontend.
Definition first_point choices initial inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle 0)initial inputs states):EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices:=
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]None None None.
Arguments first_point choices {initial inputs states} view.
Theorem actual_idle choices reset_inputs initial inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle 0)initial inputs states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0.
Proof.
 move=>Init. have[root[Root[_ Seed]]]:=DUTIBFStateInitialization.DUTIBFStateInitialization.initial_zero choices reset_inputs initial Init.
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view 51294%num 2 46572%num DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix root Root DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after DUTIBFStateInitialization.DUTIBFStateInitialization.pending_frame.
 by rewrite Carry Seed.
Qed.
Print Assumptions actual_idle.
End IMCPCInitialFrontend.
