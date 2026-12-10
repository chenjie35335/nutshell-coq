From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require EXMemoryPendingFlowExecution ActualResetInputWidth.
Module EXMemoryExecutionReset.
Theorem next_busy_reset_clear q choices initial whole k older inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older inputs states)tokens stores entry labels cache query output:
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole k older inputs states view tokens stores entry labels cache query output ->
 is_zero(Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false ->
 is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=> Execution Busy.
 destruct Execution as[initial_inputs inputs states view Initialize Prefix FirstHistory
 |n older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Previous Prefix NextHistory].
 - have[_[_[_[_[_[_[_ Idle]]]]]]]:=EXMemoryPendingControlInitial.EXMemoryPendingControlInitial.first_physical_control _ _ _ _ _ _ view Initialize.
   rewrite Idle in Busy. discriminate Busy.
 - have Current:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ NextHistory(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v1).
   exact(ActualResetInputWidth.ActualResetInputWidth.next_busy_reset_clear choices(LoFormalExpr.LoFormalExpr.Cycle n)(LoFormalExpr.LoFormalExpr.Cycle n.+1)older i0 s0 i1 s1 v0 v1 initial whole n.+1 Current Busy).
Qed.
Print Assumptions next_busy_reset_clear.
End EXMemoryExecutionReset.
