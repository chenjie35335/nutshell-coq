From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require LoadSynchronizedReceiptExecution MisaIMReferenceHistory ReferenceIMCSRGuardExclusion MisaReferenceClockEffects ParameterizedRFTransitionCone ReferenceRFStandardSourceLeaves.
Module MisaIMSynchronizedRun.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module M:=MisaIMReferenceHistory.MisaIMReferenceHistory.
Module G:=ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module L:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
(* This is solely the IM instruction domain of each real reference edge.
   It includes all 65 IM instructions, independent of rd/operands/results.
   It makes no statement about MISA, owners, RF or PC correspondence. *)
Definition im_run_support choices initial whole:Prop:=
 forall current records,S.execution choices initial whole current records ->
 G.im_or_idle(P.actual choices current).
Theorem construct_history choices initial whole:
 im_run_support choices initial whole ->
 forall current records,S.execution choices initial whole current records ->
 exists seen,M.history choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)seen.
Proof.
 move=>Support current records Execution.
 induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - exists false. exact(M.first choices reset_inputs initial 0 inputs states view Init Eval).
 - have IM:=Support before records Past.
   destruct IH as[seen History].
   destruct Link as[k older i0 s0 i1 s1 tok origin captured queued credit pending buffered v0 v1 Execution Prefix Trace1].
   cbn[P.point_of P.cycle P.states P.inputs P.actual P.tokens P.stores P.entry]in History,IM,Eval|-*.
   exists(seen || ~~is_zero(Store.acc 8902%num(A.lane_store v0))).
   exact(M.next choices k older i0 s0 i1 s1 tok seen v0 v1 History Eval IM).
Qed.
Theorem actual_reference_c choices initial whole:
 im_run_support choices initial whole ->
 forall current records,S.execution choices initial whole current records ->
 exists seen,M.history choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)seen /\
 extract 2 2(Store.acc 14662%num(A.lane_store(P.actual choices current)))=[::seen].
Proof.
 move=>Support current records Execution.
 have[seen History]:=construct_history choices initial whole Support current records Execution.
 exists seen. split;first exact History.
 have[state[Root Bit]]:=M.actual_c_bit choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)seen History.
 rewrite(V.view_root(P.actual choices current))in Root. injection Root as Same. subst state.
 rewrite(MisaReferenceClockEffects.MisaReferenceClockEffects.actual_old(P.actual choices current))L.fit_uint_low
 (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 2 2 64 _ Logic.eq_refl). exact Bit.
Qed.
Print Assumptions actual_reference_c.
End MisaIMSynchronizedRun.
