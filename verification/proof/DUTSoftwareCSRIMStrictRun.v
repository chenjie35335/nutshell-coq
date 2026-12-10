From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel NutCoreStatic DUTSoftwareCSRClockHold DUTSoftwareCSRBindings CSRSoftwareWriteBaseZero DUTIMCSRNonwrite FrontendIMInstructionDomain FrontendIMStrictJointRun LoadSynchronizedReceiptExecution ReferenceRFEventReads ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module DUTSoftwareCSRIMStrictRun.
Module B:=DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.
Module Clock:=DUTSoftwareCSRClockHold.DUTSoftwareCSRClockHold.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module IM:=FrontendIMStrictJointRun.FrontendIMStrictJointRun.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Lemma strict_ledger choices initial whole current records:
 S.execution choices initial whole current records ->
 exists events,ledger_history choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)events.
Proof.
 move=>Execution. induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - exists[::]. exact(ledger_first choices reset_inputs initial 0 inputs states view Init Eval).
 - destruct IH as[events Ledger].
   destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
   cbn[P.point_of P.cycle P.states P.inputs P.actual P.tokens P.stores]in Ledger,Eval|-*.
   have Next:=ledger_next choices k older i0 s0 i1 s1 tokens stores events v0 v1 Ledger Eval.
   eexists. exact Next.
Qed.
Theorem actual_nonwrite choices reset_sample initial whole:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->
 forall current records,S.execution choices initial whole current records ->
 (is_zero(Store.acc 41543%num(A.lane_store(P.actual choices current)))=true \/
 Store.acc 41539%num(A.lane_store(P.actual choices current))=from_nat 7 0).
Proof.
 move=>Init Domain current records Execution.
 have[events Ledger]:=strict_ledger choices initial whole current records Execution.
 have History:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)events Ledger.
 have[ValidIM _]:=IM.valid_im_at_point choices reset_sample initial whole Init Domain current records Execution.
 exact(DUTIMCSRNonwrite.DUTIMCSRNonwrite.actual_nonwrite choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)(P.previous choices current)(P.inputs choices current)(P.actual choices current)History ValidIM).
Qed.
Theorem state_zero choices reset_sample initial whole:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->
 forall current records,S.execution choices initial whole current records ->
 forall kind,Store.acc(B.reg kind)(A.lane_store(P.actual choices current))=zeros 64 /\
 Store.acc(B.target kind true)(A.lane_store(P.actual choices current))=zeros 64.
Proof.
 move=>Initialize Domain current records Execution.
 induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - move=>kind. split.
   + exact(Clock.first_zero choices reset_inputs initial(F.Cycle 0)inputs states view kind false Init).
   + exact(Clock.first_zero choices reset_inputs initial(F.Cycle 0)inputs states view kind true Init).
 - have Nonwrite:=actual_nonwrite choices reset_sample initial whole Initialize Domain before records Past.
   have Clear:=CSRSoftwareWriteBaseZero.CSRSoftwareWriteBaseZero.actual_nonwrite_path (P.actual choices before) Nonwrite.
   destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
   cbn[P.point_of P.cycle P.states P.inputs P.actual P.tokens P.stores]in IH,Clear|-*.
   move=>kind.
   exact(Clock.adjacent_zero choices(F.Cycle k)(F.Cycle k.+1)older i0 s0 i1 s1 v0 v1 kind Clear(proj1(IH kind))).
Qed.
Theorem actual_zero choices reset_sample initial whole:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->
 forall current records,S.execution choices initial whole current records ->
 forall kind,Store.acc(B.reg kind)(A.lane_store(P.actual choices current))=zeros 64.
Proof.
 move=>Init Domain current records Execution kind.
 exact(proj1(state_zero choices reset_sample initial whole Init Domain current records Execution kind)).
Qed.
Theorem actual_delayed_zero choices reset_sample initial whole:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->
 forall current records,S.execution choices initial whole current records ->
 forall kind,Store.acc(B.target kind true)(A.lane_store(P.actual choices current))=zeros 64.
Proof.
 move=>Init Domain current records Execution kind.
 exact(proj2(state_zero choices reset_sample initial whole Init Domain current records Execution kind)).
Qed.
Print Assumptions actual_delayed_zero.
End DUTSoftwareCSRIMStrictRun.
