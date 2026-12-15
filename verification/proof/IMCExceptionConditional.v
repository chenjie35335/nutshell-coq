From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCExceptionObservationBoundary.
Module IMCExceptionConditional.
Import IMCExceptionTerminalSource.IMCExceptionTerminalSource.
Import IMCExceptionObservedRun.IMCExceptionObservedRun.
Import IMCExceptionSavedEndpoints.IMCExceptionSavedEndpoints.
Import IMCExceptionObservationBoundary.IMCExceptionObservationBoundary.
Import IMCExceptionOverallRun.IMCExceptionOverallRun.
Local Opaque lo_module_0_stmts TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module Store.acc.

(* The forty observations include the per-comparison data and address
   restrictions already present on 79, 80 and 82. Neither the winning
   trap cause nor the representation of MTVAL is needed for these. *)
Theorem generated_forty choices samples result :
 generated_lo_run choices samples=Some result -> conditions choices samples ->
 event_inputs choices samples ->
 outcomes choices samples (LoFormalCircuit.LoFormalCircuit.observation_phase samples)
   (LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Law Inputs.
 have [_ [_ [[Forty _]|Gap]]]:=alternatives choices samples result Run Law;first exact Forty.
 exact(False_rect _ (event_complete choices samples Law Inputs Gap)).
Qed.

(* The code and PC fields have no dependency on the format of a
   misaligned address. The case full=false carries their own invariant. *)
Theorem generated_codes_only choices samples result :
 generated_lo_run choices samples=Some result -> conditions choices samples ->
 event_inputs choices samples -> priority_inputs choices samples ->
 codes choices (LoFormalCircuit.LoFormalCircuit.observation_phase samples)
    (LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Law Inputs Priority.
 have [Three|[start [Init [Gap|Field]]]]:=generated_codes choices samples result Run Law;first exact Three.
 - exact(False_rect _ (event_complete choices samples Law Inputs (refine_event choices samples start Law Init Gap))).
 - destruct Field as [ex [before [after [records [i [H [A [B [Prior [_ [_ [Row [Bad Bound]]]]]]]]]]]]].
   have [_ Domain]:=Law. have [Legal [Startup _]]:=Domain start Init.
   have [Access|[Win _]]:=IMCExceptionTenWinner.IMCExceptionTenWinner.agree_or_access
     choices samples start Init Legal Startup ex before after records i H A B Prior Row;
     last exact(False_rect _ (Bad Win)).
   have [Valid _]:=IMCExceptionReferenceWord.IMCExceptionReferenceWord.selected_raw
      (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after) i (proj1 Row).
   have Trigger:=raw_trigger (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after) i Row.
   have [Same On]:=Priority start Init ex before after records H A B Bound Valid Access i Trigger.
   subst i. exact(False_rect _ (Bad (first_break (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices ex) On))).
Qed.

Theorem generated_saved choices samples result :
 generated_lo_run choices samples=Some result -> conditions choices samples ->
 event_inputs choices samples -> priority_inputs choices samples -> format_inputs choices samples ->
 five choices (LoFormalCircuit.LoFormalCircuit.observation_phase samples)
    (LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Law Inputs Priority Format.
 have [_ [_ [[_ [Five|Fields]]|Gap]]]:=alternatives choices samples result Run Law;first exact Five.
 - exact(False_rect _ (saved_complete choices samples Priority Format Fields)).
 - exact(False_rect _ (event_complete choices samples Law Inputs Gap)).
Qed.

Theorem generated_assert31 choices samples result :
 generated_lo_run choices samples=Some result -> conditions choices samples ->
 event_inputs choices samples -> priority_inputs choices samples -> format_inputs choices samples ->
 lo_assert_backend_wbu_checker_assert_66_31 choices (LoFormalCircuit.LoFormalCircuit.observation_phase samples)
    (LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Law Inputs Priority Format.
 have [_ [_ [MT _]]]:=generated_saved choices samples result Run Law Inputs Priority Format.
 exact MT.
Qed.
End IMCExceptionConditional.
