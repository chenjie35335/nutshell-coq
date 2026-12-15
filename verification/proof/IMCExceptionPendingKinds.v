From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCExceptionReferenceBareRun IMCExceptionObservedRun.
Module IMCExceptionPendingKinds.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionReferenceOrigin.IMCExceptionReferenceOrigin.
Import IMCExceptionReferenceOriginDefault.IMCExceptionReferenceOriginDefault.
Import IMCExceptionReferenceBareRun.IMCExceptionReferenceBareRun.
Import IMCExceptionJointIteration.IMCExceptionJointIteration.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionOwnerDecision.IMCExceptionOwnerDecision.
Import IMCExceptionObservedRun.IMCExceptionObservedRun.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module TE.vtyp Store.acc.
Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq(VarOrder.T*seq bits)).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.

(* An explicit disjunction of remaining proof cases. Neither the absence
   of these cases nor a result for the cause comparison is assumed. *)
Definition kind (p:point choices) :=
 let s:=wires p in
 (Store.acc 8462%num s=[::true] /\ is_zero(Store.acc 14810%num s)=true) \/
 (is_zero(Store.acc 14810%num s)=false /\
   ((Store.acc 8462%num s=[::false] /\ exists i, selected_fault s i) \/
    jump_or_branch (actual choices p)=true \/
    (no_handler_at s /\ Store.acc 14917%num s=from_nat 6 2))).
Definition remaining bound :=
 exists initial ex before after records, initialized choices samples initial /\
  LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole ex records /\
  edge choices samples initial ex before /\ edge choices samples initial before after /\
  invariant choices initial whole before /\
  IMCExceptionRunAlternatives.IMCExceptionRunAlternatives.residual choices before after /\
  is_zero(Store.acc 9772%num(wires after))=false /\ kind after /\ Nat.le (cycle choices after) bound.

Lemma sharpen_route initial bound :
 event_scope choices samples -> initialized choices samples initial ->
 IMCExceptionRunAlternatives.IMCExceptionRunAlternatives.pending choices samples initial bound ->
 remaining bound.
Proof.
 move=>Policy Init [ex [before [after [records [Run [[L0 E0] [[L1 E1] [Past [Gap Bound]]]]]]]]].
 have [Legal Startup]:=Policy initial Init.
 have WB:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Run L0 E0.
 have Check:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ WB L1 E1.
 have Positive:0<cycle choices after by destruct L1;reflexivity.
 have Machine:=IMCExceptionStatusRun.IMCExceptionStatusRun.reference_machine choices samples initial Init Legal Startup
     after _ Check Positive.
 have Class:=exact_positive choices samples initial Init Legal Startup after _ Check Positive.
 exists initial,ex,before,after,records. split;first exact Init. split;first exact Run.
 split;first exact(conj L0 E0). split;first exact(conj L1 E1). split;first exact Past.
 split;first exact Gap.
 have Valid:is_zero(Store.acc 9772%num(wires after))=false.
 { destruct Gap as [[_ [_ [_ [V _]]]]|[_ [_ [V _]]]];first exact V. by rewrite V. }
 split;first exact Valid. split;last exact Bound.
 have Report: is_zero(Store.acc 14810%num(wires after))=false -> kind after.
 { move=>Event. right. split;first exact Event.
   destruct (proj1 Class Event) as [_ [[i Hit]|[Jump|Default]]].
   - destruct Gap as [[_ [Flag _]]|[_ [_ [_ None]]]].
     + left. split;first exact Flag. by exists i.
     + exact(False_rect _ (None i Hit)).
   - right. by left.
   - right. right. split;first exact Default.
     exact(IMCExceptionReferenceOriginIllegal.IMCExceptionReferenceOriginIllegal.illegal_cause
       (actual choices after) Machine Valid (proj2(active_default _ Valid) Default)). }
 case E:(is_zero(Store.acc 14810%num(wires after)));last exact(Report E).
 destruct Gap as [[_ [_ [_ [_ Event]]]]|[_ [Flag _]]].
 - by rewrite E in Event.
 - left. exact(conj Flag E).
Qed.

Lemma sharpen initial bound :
 conditions choices samples -> initialized choices samples initial ->
 IMCExceptionRunAlternatives.IMCExceptionRunAlternatives.pending choices samples initial bound ->
 remaining bound.
Proof. move=>Domain. exact(sharpen_route initial bound (scope_of_conditions choices samples Domain)). Qed.
Theorem alternatives result :
 generated_lo_run choices samples=Some result -> conditions choices samples ->
 outcomes choices samples (LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result) \/
 remaining (Nat.pred(LoFormalCircuit.LoFormalCircuit.input_count samples)).
Proof.
 move=>Run Domain. destruct(generated_alternatives choices samples result Run Domain)
   as [Done|[initial [Init Pending]]].
 - by left.
 - right. exact(sharpen initial _ Domain Init Pending).
Qed.
End Run.
End IMCExceptionPendingKinds.
