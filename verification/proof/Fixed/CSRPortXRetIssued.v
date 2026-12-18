From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutFixed Require Import CSRPortOpcode CSRPortPattern CSRPortDecoderPaths CSRPortNonzero CSRPortQueueRead
 CSRPortQueuePush CSRPortIssueRegisters CSRPortIssueCapture CSRPortLoggedIssue
 RFPortObservation RFPortCSRHistory EventPortSignals CSRPortHistoryExtras RFPortProduct.
From NutFixed Require Import DUTAdd64Cone CSRPortEventClear CSRPortEventTrace CSRPortDecoderOverride CSRPortDecoderFault.
From NutFixed Require Import CSRPortCommandTable CSRPortCommandOverride CSRPortCommandInputs CSRPortThreeView RFPortCSRRight
 CSRPortIdleTypes CSRPortIdleWiring CSRPortXRetDUT.
From NutFixed Require Import CSRPortCommandEX CSRPortXRetLocal CSRPortCommitReady.
Module CSRPortXRetIssued.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFObservation
 CSRPortCommandTable.CSRPortCommandTable CSRPortData.CSRPortData CSRPortXRetLocal.CSRPortXRetLocal.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma not_nop op:bits32 op<>from_nat 32 19.
Proof. by destruct op;vm_compute;discriminate. Qed.
Section Commit.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x := (lane_store v).
Local Notation y := (lane_store u).
Variables (init:seq (VarOrder.T*bits)) (start:C.circuit_state)
 (samples:seq (seq (VarOrder.T * bits))) (past:seq Store.t).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start.
Hypothesis Log:logged choices start samples s0 (x::past).
Hypothesis Pass:CSRPortEventClear.CSRPortEventClear.pass (CSRPortEventTrace.CSRPortEventTrace.origin past).
Hypothesis Live:active y 11610%num=true.
Theorem command_path op : compact op=false -> Store.acc 19145%num y=bits32 op ->
 CSRPortXRetDUT.CSRPortXRetDUT.jump x (address op).
Proof.
 move=> Non Code.
 have NotNop:Store.acc 19145%num y<>from_nat 32 19 by rewrite Code; exact (not_nop op).
 have [Eq _]:=CSRPortThreeView.CSRPortThreeView.committed v w u (negbTE Live) NotNop.
 have [Valid Flush]:=CSRPortCommitReady.CSRPortCommitReady.transfer v w u Live.
 rewrite Eq in Code.
 exact (CSRPortCommandEX.CSRPortCommandEX.function_code _ _ _ _ _ _ _ op Init Log Non Code Pass Valid Flush).
Qed.
Theorem illegal_m : Store.acc 19145%num y=bits32 Mret -> non_machine y ->
 active x 78233%num=true /\ active x 78525%num=false /\ active y 65837%num=true.
Proof.
 move=> Code Bad. exact (illegal_m_pair (PCPortRegisters.PCPortRegisters.snap v)
  (PCPortRegisters.PCPortRegisters.snap u) (command_path Mret Logic.eq_refl Code) Live Code Bad).
Qed.
Theorem illegal_s : Store.acc 19145%num y=bits32 Sret -> forbidden_s y ->
 active x 78131%num=true /\ active x 78525%num=false /\ active y 65837%num=true.
Proof.
 move=> Code Bad. exact (illegal_s_pair (PCPortRegisters.PCPortRegisters.snap v)
  (PCPortRegisters.PCPortRegisters.snap u) (command_path Sret Logic.eq_refl Code) Live Code Bad).
Qed.
End Commit.
Print Assumptions illegal_m.
Print Assumptions illegal_s.
End CSRPortXRetIssued.
