From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require LoadSynchronizedReceiptExecution MisaIMReferenceHistory ReferenceIMCSRGuardExclusion MisaReferenceClockEffects ParameterizedRFTransitionCone ReferenceRFStandardSourceLeaves.
Module MisaIMSynchronizedRun.










(* This is solely the IM instruction domain of each real reference edge.
   It includes all 65 IM instructions, independent of rd/operands/results.
   It makes no statement about MISA, owners, RF or PC correspondence. *)
Definition im_run_support choices initial whole:Prop:=
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_or_idle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current).
Theorem construct_history choices initial whole:
 im_run_support choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 exists seen,MisaIMReferenceHistory.MisaIMReferenceHistory.history choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)seen.
Proof.
 move=>Support current records Execution.
 induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - exists false. exact(MisaIMReferenceHistory.MisaIMReferenceHistory.first choices reset_inputs initial 0 inputs states view Init Eval).
 - have IM:=Support before records Past.
   destruct IH as[seen History].
   destruct Link as[k older i0 s0 i1 s1 tok origin captured queued credit pending buffered v0 v1 Execution Prefix Trace1].
   cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry]in History,IM,Eval|-*.
   exists(seen || ~~is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))).
   exact(MisaIMReferenceHistory.MisaIMReferenceHistory.next choices k older i0 s0 i1 s1 tok seen v0 v1 History Eval IM).
Qed.
Theorem actual_reference_c choices initial whole:
 im_run_support choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 exists seen,MisaIMReferenceHistory.MisaIMReferenceHistory.history choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)seen /\
 extract 2 2(Store.acc 14662%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=[::seen].
Proof.
 move=>Support current records Execution.
 have[seen History]:=construct_history choices initial whole Support current records Execution.
 exists seen. split;first exact History.
 have[state[Root Bit]]:=MisaIMReferenceHistory.MisaIMReferenceHistory.actual_c_bit choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)seen History.
 rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))in Root. injection Root as Same. subst state.
 rewrite(MisaReferenceClockEffects.MisaReferenceClockEffects.actual_old(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
 (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 2 2 64 _ Logic.eq_refl). exact Bit.
Qed.
Print Assumptions actual_reference_c.
End MisaIMSynchronizedRun.
