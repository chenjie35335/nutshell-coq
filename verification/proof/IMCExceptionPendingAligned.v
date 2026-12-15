From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCExceptionReferenceParityRun IMCExceptionMisaHistory IMCExceptionReferenceJump IMCExceptionPendingKinds.
Module IMCExceptionPendingAligned.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionReferenceBareRun.IMCExceptionReferenceBareRun.
Import IMCExceptionJointIteration.IMCExceptionJointIteration.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionOwnerDecision.IMCExceptionOwnerDecision.
Import IMCExceptionObservedRun.IMCExceptionObservedRun.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module TE.vtyp Store.acc.

Definition cases (s:Store.t) :=
 (Store.acc 8462%num s=[::true] /\ is_zero(Store.acc 14810%num s)=true) \/
 (is_zero(Store.acc 14810%num s)=false /\
   ((Store.acc 8462%num s=[::false] /\ exists i, selected_fault s i) \/
    (no_handler_at s /\ Store.acc 14917%num s=from_nat 6 2))).
Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq(VarOrder.T*seq bits)).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Definition remaining bound :=
 exists initial ex before after records, initialized choices samples initial /\
  LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole ex records /\
  edge choices samples initial ex before /\ edge choices samples initial before after /\
  invariant choices initial whole before /\
  IMCExceptionRunAlternatives.IMCExceptionRunAlternatives.residual choices before after /\
  is_zero(Store.acc 9772%num(wires after))=false /\ cases (wires after) /\ Nat.le (cycle choices after) bound.

Lemma eliminate_route bound :
 event_scope choices samples ->
 IMCExceptionPendingKinds.IMCExceptionPendingKinds.remaining choices samples bound ->
 remaining bound.
Proof.
 move=>Policy [initial [ex [before [after [records
   [Init [Run [[L0 E0] [[L1 E1] [Past [Gap [Valid [Kind Bound]]]]]]]]]]]]].
 have [Legal Startup]:=Policy initial Init.
 have WB:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Run L0 E0.
 have Check:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ WB L1 E1.
 have Positive:0<cycle choices after by destruct L1;reflexivity.
 have C:=IMCExceptionMisaHistory.IMCExceptionMisaHistory.c_enabled choices samples initial
   Init Legal Startup after _ Check Positive.
 have Aligned:=IMCExceptionReferenceParityRun.IMCExceptionReferenceParityRun.current_even choices samples initial
   Init Legal Startup after _ Check Positive.
 have Branch:=IMCExceptionReferenceJump.IMCExceptionReferenceJump.jump_clear (actual choices after) C Aligned.
 exists initial,ex,before,after,records. split;first exact Init. split;first exact Run.
 split;first exact(conj L0 E0). split;first exact(conj L1 E1). split;first exact Past.
 split;first exact Gap. split;first exact Valid. split;last exact Bound.
 destruct Kind as [DUT|[Ref [Row|[Jump|Default]]]].
 - by left.
 - right. split;first exact Ref. by left.
 - by rewrite Branch in Jump.
 - right. split;first exact Ref. by right.
Qed.

Theorem eliminate_alignment bound :
 conditions choices samples ->
 IMCExceptionPendingKinds.IMCExceptionPendingKinds.remaining choices samples bound ->
 remaining bound.
Proof. move=>Domain. exact(eliminate_route bound (scope_of_conditions choices samples Domain)). Qed.
Theorem alternatives result :
 generated_lo_run choices samples=Some result -> conditions choices samples ->
 outcomes choices samples (LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result) \/
 remaining (Nat.pred(LoFormalCircuit.LoFormalCircuit.input_count samples)).
Proof.
 move=>Run Domain.
 destruct(IMCExceptionPendingKinds.IMCExceptionPendingKinds.alternatives choices samples result Run Domain)
   as [Done|Open].
 - by left.
 - right. exact(eliminate_alignment _ Domain Open).
Qed.
End Run.
End IMCExceptionPendingAligned.
