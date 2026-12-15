From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCExceptionSavedEndpoints IMCExceptionStatusEndpoints
 IMCExceptionPendingAligned IMCExceptionReferenceOriginScope IMCExceptionTenWinner IMCExceptionAccessSite IMCExceptionDUTOnly.

From NutProof Require IMCExceptionDUTOnlyAligned.
Module IMCExceptionOverallRun.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionOwnerDecision.IMCExceptionOwnerDecision.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionJointIteration.IMCExceptionJointIteration.
Import IMCExceptionSavedRun.IMCExceptionSavedRun.
Import IMCExceptionObservedRun.IMCExceptionObservedRun.
Import IMCExceptionSavedEndpoints.IMCExceptionSavedEndpoints.
Import IMCExceptionReferenceOriginPartition.IMCExceptionReferenceOriginPartition.
Import IMCExceptionReferenceOriginScope.IMCExceptionReferenceOriginScope.
Import IMCExceptionSystemWinners.IMCExceptionSystemWinners.
Import IMCExceptionReferenceOriginWinning.IMCExceptionReferenceOriginWinning.
Import IMCExceptionSystemMemoryRow.IMCExceptionSystemMemoryRow.
Import IMCExceptionSavedDecide.IMCExceptionSavedDecide.
Import IMCExceptionTenWinner.IMCExceptionTenWinner.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module Store.acc.

(* The remaining checker cases are conclusions on actual synchronized
   prefixes. No instruction row, source address, or event is globally
   excluded here. Distinguish an event disagreement from a disagreement
   about fields saved on an event present on both processors. *)
Definition open_event {choices} (ex after:point choices) :=
 let s:=wires after in
 (Store.acc 8462%num s=[::true] /\ is_zero(Store.acc 14810%num s)=true /\
   (IMCExceptionAccessSite.IMCExceptionAccessSite.access_site ex \/
    IMCExceptionDUTOnly.IMCExceptionDUTOnly.compressed_misalignment (wires ex) s)) \/
 (is_zero(Store.acc 14810%num s)=false /\
   omitted_word (Store.acc 9773%num s) /\ Store.acc 14917%num s=from_nat 6 2).
Definition field_problem {choices} (ex after:point choices) i :=
 (IMCExceptionAccessSite.IMCExceptionAccessSite.access_site ex /\
  ~ dut_selected (actual choices ex) (priority_index i)) \/
 (memory i /\ ~MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical
   (IMCExceptionReferenceFaultAddress.IMCExceptionReferenceFaultAddress.effective (wires after))).
Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices) (samples:seq(VarOrder.T*seq bits)).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let final_cycle:=Nat.pred(LoFormalCircuit.LoFormalCircuit.input_count samples).
Definition unresolved_to bound :=
 (exists initial ex before after records, initialized choices samples initial /\
  LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole ex records /\
  edge choices samples initial ex before /\ edge choices samples initial before after /\
  invariant choices initial whole before /\
  IMCExceptionRunAlternatives.IMCExceptionRunAlternatives.residual choices before after /\
  is_zero(Store.acc 9772%num(wires after))=false /\ open_event ex after /\
  Nat.le (cycle choices after) bound).
Definition unresolved := unresolved_to final_cycle.
Definition unresolved_fields :=
 exists initial ex before after records i, initialized choices samples initial /\
  LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole ex records /\
  edge choices samples initial ex before /\ edge choices samples initial before after /\
  invariant choices initial whole before /\ IMCExceptionSavedOrdinary.IMCExceptionSavedOrdinary.saved_at before /\
  wb_event before=true /\ selected_fault (wires after) i /\
  field_problem ex after i /\ Nat.le (cycle choices after) final_cycle.

Lemma refine_fields initial :
 conditions choices samples -> initialized choices samples initial ->
 row_gap choices samples initial true final_cycle -> unresolved_fields.
Proof.
 move=>[_ Law] Init [ex [before [after [records [i [Run [E0 [E1 [Prior [Pair [WB [Row [Bad Bound]]]]]]]]]]]]].
 have [Legal [Startup _]]:=Law initial Init.
 exists initial,ex,before,after,records,i.
 split;first exact Init. split;first exact Run. split;first exact E0. split;first exact E1.
 split;first exact Prior. split;first exact(IMCExceptionSavedOrdinary.IMCExceptionSavedOrdinary.all_saved before Pair). split;first exact WB. split;first exact Row.
 split;last exact Bound.
 destruct(priority ex (priority_index i)) as [Winner|Different].
 - right.
   have Format:~IMCExceptionFaultAddressPair.IMCExceptionFaultAddressPair.address_format (wires after)
     (IMCExceptionWinnerRows.IMCExceptionWinnerRows.kind i).
   { move=>F. exact(Bad (conj Winner F)). }
   destruct i;first [exact(conj I Format)|exfalso;exact(Format I)].
 - left. split;last exact Different.
   have [Access|[Win _]]:=agree_or_access choices samples initial Init Legal Startup
      ex before after records i Run E0 E1 Prior Row;last exact(False_rect _ (Different Win)).
   have [Valid _]:=IMCExceptionReferenceWord.IMCExceptionReferenceWord.selected_raw (actual choices after) i (proj1 Row).
   exact(proj1(IMCExceptionAccessSite.IMCExceptionAccessSite.witness choices samples initial
      ex before after records Init Run (proj1 E0) (proj1 E1) Valid Access)).
Qed.

Lemma refine_route_to bound initial :
 event_scope choices samples -> initialized choices samples initial ->
 IMCExceptionRunAlternatives.IMCExceptionRunAlternatives.pending choices samples initial bound ->
 unresolved_to bound.
Proof.
 move=>Domain Init Pending.
 have Prior:=IMCExceptionPendingKinds.IMCExceptionPendingKinds.sharpen_route choices samples initial bound
     Domain Init Pending.
 have [start [ex [before [after [records
   [Begin [Run [[L0 E0] [[L1 E1] [Past [Gap [Valid [Kind Bound]]]]]]]]]]]]]:=
     IMCExceptionPendingAligned.IMCExceptionPendingAligned.eliminate_route choices samples bound Domain Prior.
 exists start,ex,before,after,records. split;first exact Begin. split;first exact Run.
 split;first exact(conj L0 E0). split;first exact(conj L1 E1). split;first exact Past.
 split;first exact Gap. split;first exact Valid. split;last exact Bound.
 destruct Kind as [DUT|[Event [Hit|[Missing Code]]]].
 - left. destruct DUT as [Trap Quiet]. split;first exact Trap. split;first exact Quiet.
   have [Legal Startup]:=Domain start Begin.
   destruct Gap as [[_ [Off _]]|[WB _]].
   + by rewrite Trap in Off.
   + exact(IMCExceptionDUTOnlyAligned.IMCExceptionDUTOnlyAligned.cases choices samples start Begin Legal Startup
       ex before after records Run (conj L0 E0) (conj L1 E1) Past WB Valid Quiet).
 - destruct Hit as [Quiet [i Row]]. have [Legal Startup]:=Domain start Begin.
   have On:=IMCExceptionTenWinner.IMCExceptionTenWinner.event choices samples start Begin Legal Startup
     ex before after records i Run (conj L0 E0) (conj L1 E1) Past Row.
   by rewrite Quiet in On.
 - right. split;first exact Event. split;last exact Code.
   have [Legal Startup]:=Domain start Begin.
   have WB:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Run L0 E0.
   have Check:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ WB L1 E1.
   have Machine:=IMCExceptionStatusRun.IMCExceptionStatusRun.reference_machine choices samples start Begin Legal Startup
     after _ Check ltac:(destruct L1;reflexivity).
   have [_ IM]:=FrontendIMCLegalStrictJointRun.FrontendIMCLegalStrictJointRun.valid_imc_at_point
     choices _ start whole Begin Legal after _ Check.
   exact(proj1(no_handler_iff (actual choices after) Machine Valid (IM Valid)) Missing).
Qed.

Lemma refine_event_to bound initial :
 conditions choices samples -> initialized choices samples initial ->
 IMCExceptionRunAlternatives.IMCExceptionRunAlternatives.pending choices samples initial bound ->
 unresolved_to bound.
Proof. move=>Domain. exact(refine_route_to bound initial (scope_of_conditions choices samples Domain)). Qed.

Definition refine_event := refine_event_to final_cycle.

(* The status assertions are independent of unresolved checker events.
   A field-only failure preserves the forty register, PC, memory and
   event comparisons that do not consume the disputed saved fields. *)
Theorem alternatives result :
 generated_lo_run choices samples=Some result -> conditions choices samples ->
 let phase:=LoFormalCircuit.LoFormalCircuit.observation_phase samples in
 let st:=LoCircuit.LoCircuit.final_state result in
 lo_assert_backend_wbu_checker_assert_74_23 choices phase st /\
 lo_assert_backend_wbu_checker_assert_58_39 choices phase st /\
 ((outcomes choices samples phase st /\ (five choices phase st \/ unresolved_fields)) \/ unresolved).
Proof.
 move=>Run Domain phase st.
 have Status:IMCExceptionStatusEndpoints.IMCExceptionStatusEndpoints.supported_run choices samples.
 { move=>initial Init. have [_ Law]:=Domain.
   have [Legal [Startup _]]:=Law initial Init. exact(conj Legal Startup). }
 split;first exact(IMCExceptionStatusEndpoints.IMCExceptionStatusEndpoints.generated_assert23
     choices samples result Run Status).
 split;first exact(IMCExceptionStatusEndpoints.IMCExceptionStatusEndpoints.generated_assert39
     choices samples result Run Status).
 destruct(generated_alternatives choices samples result Run Domain)as[Forty|[initial [Init Gap]]].
 - destruct(generated_five choices samples result Run Domain) as[Five|[initial [Init [Gap|Row]]]].
   + left. exact(conj Forty (or_introl Five)).
   + right. exact(refine_event initial Domain Init Gap).
   + left. split;first exact Forty. right. exact(refine_fields initial Domain Init Row).
 - right. exact(refine_event initial Domain Init Gap).
Qed.
End Run.
End IMCExceptionOverallRun.
