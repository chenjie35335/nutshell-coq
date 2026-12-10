From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryRequestPipelineTrace EXMemoryPendingFlowExecution ReferenceRFEventReads.
Module MemoryActualTraceLedger.
Module H:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Theorem from_trace q choices initial whole k states tokens stores entry labels cache query output:
 H.history q choices initial whole k states tokens stores entry labels cache query output ->
 exists events,ledger_history choices k states tokens stores events.
Proof.
 move=>History.
 induction History as[reset_inputs k edge_inputs states view Init Eval Reach|k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Past IH Eval Reach].
 - exists[::]. exact(ledger_first choices reset_inputs initial k edge_inputs states view Init Eval).
 - destruct IH as[events Ledger]. eexists. exact(ledger_next choices k older i0 s0 i1 s1 tokens stores events v0 v1 Ledger Eval).
Qed.
End MemoryActualTraceLedger.
Print Assumptions MemoryActualTraceLedger.from_trace.
