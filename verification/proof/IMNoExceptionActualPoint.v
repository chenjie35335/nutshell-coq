From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require IMNoExceptionExecutionDomain DUTFrontendPipelineExecution LoadSynchronizedReceiptExecution EXMemoryPendingFlowExecution EXMemoryRequestPipelineTrace.
Module IMNoExceptionActualPoint.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module E:=DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module EF:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module T:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Theorem reached choices initial whole current records:
 S.execution choices initial whole current records ->
 E.reached choices initial whole(P.cycle choices current)(A.lane_store(P.actual choices current)).
Proof.
 move=>Execution. have Actual:=S.actual_execution choices initial whole current records Execution.
 have Trace:=EF.projects_trace Q.LoadQueue choices initial whole(P.cycle choices current)(P.previous choices current)(P.inputs choices current)(P.states choices current)(P.actual choices current)(P.tokens choices current)(P.stores choices current)(P.entry choices current)(P.labels choices current)(P.cache choices current)(P.query choices current)(P.output choices current)Actual.
 exact(T.current_reached Q.LoadQueue choices initial whole(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)(P.entry choices current)(P.labels choices current)(P.cache choices current)(P.query choices current)(P.output choices current)Trace(V.view_state(P.actual choices current))(V.view_root(P.actual choices current))).
Qed.
Theorem dut_clear choices initial whole current records:
 D.domain choices initial whole ->S.execution choices initial whole current records ->D.dut_clear(A.lane_store(P.actual choices current)).
Proof. move=>Domain Execution. exact(D.reached_dut_clear choices initial whole(P.cycle choices current)(A.lane_store(P.actual choices current))Domain(reached choices initial whole current records Execution)). Qed.
Theorem reference_clear choices initial whole current records:
 D.domain choices initial whole ->S.execution choices initial whole current records ->D.reference_clear(A.lane_store(P.actual choices current)).
Proof. move=>Domain Execution. exact(D.reached_reference_clear choices initial whole(P.cycle choices current)(A.lane_store(P.actual choices current))Domain(reached choices initial whole current records Execution)). Qed.
End IMNoExceptionActualPoint.
Print Assumptions IMNoExceptionActualPoint.reached.
Print Assumptions IMNoExceptionActualPoint.dut_clear.
Print Assumptions IMNoExceptionActualPoint.reference_clear.
