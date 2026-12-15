From NutProof Require IMCExceptionRouting.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCOriginalPC45HeadAssertion IMCPCHeadOriginal45Observation.
From NutProof Require IMCExceptionRunAlternatives IMCExceptionMemoryCheckedStep IMCExceptionSyncedEvents IMCExceptionEventPoint.
Module IMCExceptionPointAssertions.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionJointIteration.IMCExceptionJointIteration IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionRFWeakJointRFComponent.IMCExceptionRFWeakJointRFComponent.
Import IMCExceptionRunAlternatives.IMCExceptionRunAlternatives.
Import IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.
Import IMCPC45ObservedFormatBoundary.IMCPC45ObservedFormatBoundary.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module Store.acc.

Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq (VarOrder.T*seq bits)) (initial:LoCircuit.LoCircuit.circuit_state).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let reset_sample:=head (LoCircuit.LoCircuit.zero_sample lo_module_0_ports) whole.
Local Notation step := (edge choices samples initial).
Local Notation history := (LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole).
Local Notation ongoing := (invariant choices initial whole).
Local Notation checked_phase := (fun p:point choices=>LoFormalExpr.LoFormalExpr.Cycle (cycle choices p)).
Local Notation guard := (LoFormalVerification.LoFormalVerification.expr_true choices).
Local Notation enable := LoFormalExpr.LoFormalExpr.PropertyEnable.
Definition prior p := is_zero(Store.acc 1297%num (wires p))=true -> ongoing p.
Definition registers p :=
 List.Forall(fun row=>GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.original_assert
   (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.number row) choices (checked_phase p) (states choices p))
   GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows.
Definition events p :=
 lo_assert_backend_wbu_checker_assert_91_6 choices (checked_phase p) (states choices p) /\
 lo_assert_backend_wbu_checker_assert_90_7 choices (checked_phase p) (states choices p) /\
 lo_assert_backend_wbu_checker_assert_87_10 choices (checked_phase p) (states choices p).
Definition memory p :=
 let st:=view_state (actual choices p) in
 lo_assert_backend_wbu_checker_assert_19_78 choices (checked_phase p) (states choices p) /\
 ((guard (checked_phase p) [::] (enable 79) lo_module_0_ports lo_module_0_stmts lo_assert_79_enable st ->
   IMCMemoryConcreteEventSupport.IMCMemoryConcreteEventSupport.store_payload_event (wires p)) ->
  lo_assert_backend_wbu_checker_assert_18_79 choices (checked_phase p) (states choices p)) /\
 ((guard (checked_phase p) [::] (enable 80) lo_module_0_ports lo_module_0_stmts lo_assert_80_enable st ->
   IMCMemoryConcreteEventSupport.IMCMemoryConcreteEventSupport.store_address_event (wires p)) ->
  lo_assert_backend_wbu_checker_assert_17_80 choices (checked_phase p) (states choices p)) /\
 lo_assert_backend_wbu_checker_assert_16_81 choices (checked_phase p) (states choices p) /\
 ((guard (checked_phase p) [::] (enable 82) lo_module_0_ports lo_module_0_stmts lo_assert_82_enable st ->
   IMCMemoryConcreteEventSupport.IMCMemoryConcreteEventSupport.load_address_event (wires p)) ->
  lo_assert_backend_wbu_checker_assert_15_82 choices (checked_phase p) (states choices p)).
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
 1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial.
Hypothesis Along:lo_assumptions_along choices samples.
Hypothesis Legal:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole.
Hypothesis Startup:IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole.
Hypothesis Net:IMCExceptionRouting.IMCExceptionRouting.routing choices initial whole.
Hypothesis Div:div_admissible choices samples initial.
Hypothesis Format:observed_format choices samples initial.

Lemma observed_pc before after records :
 history before records -> step before after -> prior before ->
 observation (actual choices after) ->
 is_zero(Store.acc 8706%num(wires after))=false /\
 Store.acc 8601%num(wires after)=Store.acc 14718%num(wires after).
Proof.
 move=>Run [Link Eval] Prior Obs.
 have [Reset Valid]:=IMCPCHeadOriginal45Observation.IMCPCHeadOriginal45Observation.observed_fields
    (actual choices after) Obs.
 have Future:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Run Link Eval.
 have [owner Slot]:exists owner,EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token (tokens choices after)=Some owner.
 { case Token:(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token (tokens choices after))=>[owner|];first by exists owner.
   have Empty:=IMCPCExpectedCursorQuietStep.IMCPCExpectedCursorQuietStep.checker_empty_valid_zero
     choices initial whole after _ Future Token.
   by rewrite Valid in Empty. }
 have WBReset:is_zero(Store.acc 7922%num(wires before))=true.
 { move:Slot. rewrite (IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.checker_tokens _ _ _ _ _ Link).
   unfold wires. case:(is_zero(Store.acc 7922%num(lane_store(actual choices before))));first by move=>_.
   discriminate. }
 have [_ Same]:=@PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices
   (checked_phase before) (previous choices before) (inputs choices before) (states choices before) (actual choices before).
 have Core:is_zero(Store.acc 1297%num(wires before))=true by rewrite /wires -Same.
 have [state _]:=Prior Core.
 have [Frontier WB]:=IMCExceptionObservedHead.IMCExceptionObservedHead.frontier_at_checker
   choices initial whole before after records state owner Run Link Eval Net Reset Slot.
 have Canonical:=Format after _ Future Obs.
 have [rv [Store _]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ Link.
 have CanonicalRV:IMWeakPCFrontier.IMWeakPCFrontier.canonical39(Store.acc 14718%num(lane_store rv))
   by rewrite Store.
 have Predicate:=proj2 (PCOriginalComparisonView.PCOriginalComparisonView.actual_predicate_iff_canonical
    choices (checked_phase before) (LoFormalExpr.LoFormalExpr.Cycle (cycle choices before).+1)
    (previous choices before) (inputs choices before) (states choices before)
    (inputs choices after) (states choices after) (actual choices before) rv (tokens choices before)
    owner Frontier WB) CanonicalRV.
 rewrite Store in Predicate.
 exact(conj Predicate (PCOriginalComparisonView.PCOriginalComparisonView.comparison_values (actual choices after) Predicate)).
Qed.

(* The three inherited memory conditions are consulted only for their own
   enabled observations. The RF relation before the step is recovered from
   the earlier induction result, including after a previous trap. *)
Theorem successful before after records :
 history before records -> step before after -> prior before ->
 advanced choices samples initial after ->
 lo_assert_backend_wbu_checker_assert_52_45 choices (checked_phase after) (states choices after) /\
 registers after /\ events after /\ memory after.
Proof.
 move=>Run [Link Eval] Prior [[current [ledger_events [Ledger Prefix]]] Branch].
 split.
 - apply(IMCOriginalPC45HeadAssertion.IMCOriginalPC45HeadAssertion.asserted_from_value (actual choices after)).
   move=>Enabled. exact(proj1 (observed_pc before after records Run (conj Link Eval) Prior
     (proj1 (enable_exact (actual choices after)) Enabled))).
 - split.
   + exact(GPRPhaseOriginalResetAssertions.GPRPhaseOriginalResetAssertions.all_from_reset_phase
       (actual choices after) (bank _ _ _ _ current)).
   + split.
     { have Future:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Run Link Eval.
       have Reached:=IMCNoExceptionActualPoint.IMCNoExceptionActualPoint.reached _ _ _ _ _ Future.
       have Sync:=Prefix _ _ (Nat.le_refl _) Reached.
       have Payload:is_zero(Store.acc 8902%num(wires after))=true ->
         Store.acc 8462%num(wires after)=[::true] ->
         is_zero(Store.acc 9772%num(wires after))=false ->
         is_zero(Store.acc 14810%num(wires after))=false ->
         Store.acc 8454%num(wires after)=Store.acc 8906%num(wires after) /\
         Store.acc 8456%num(wires after)=Store.acc 8909%num(wires after).
       { move=>Clear Active Valid Raise.
         have Reset:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
           choices initial whole after _ Startup Future ltac:(destruct Link;reflexivity).
         have PC:=proj2 (observed_pc before after records Run (conj Link Eval) Prior
           (PC45ActualEnable.PC45ActualEnable.actual_enable (actual choices after) Valid Reset)).
         exact(IMCExceptionEventPoint.IMCExceptionEventPoint.linked choices samples initial before after records
           Init Along Run Link Eval (proj2 (proj2 (proj2 Branch))) Active Valid Raise PC). }
       split.
       - apply(IMCExceptionSyncedEvents.IMCExceptionSyncedEvents.payload (actual choices after) Sync
           IMCExceptionEventCases.IMCExceptionEventCases.Instruction6).
         move=>C A V E. exact(proj1 (Payload C A V E)).
       - split.
         + apply(IMCExceptionSyncedEvents.IMCExceptionSyncedEvents.payload (actual choices after) Sync
             IMCExceptionEventCases.IMCExceptionEventCases.PC7).
           move=>C A V E. exact(proj2 (Payload C A V E)).
         + exact(IMCExceptionSyncedEvents.IMCExceptionSyncedEvents.valid (actual choices after) Sync). }
     have Old:is_zero(Store.acc 1297%num(wires before))=true ->
       RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation (view_state (actual choices before)).
     { move=>Running. have [old _]:=Prior Running. exact(bank _ _ _ _ old Running). }
     split;first exact(IMCExceptionMemoryCheckedStep.IMCExceptionMemoryCheckedStep.write_width78
       choices samples initial before after records Init Along Branch Run Link Eval).
     split;first exact(IMCExceptionMemoryStoreDataSameExecutionStep.IMCExceptionMemoryStoreDataSameExecutionStep.store_data79
       choices samples initial before after records Init Along Branch Old Run Link Eval).
     split;first exact(IMCExceptionMemoryStoreAddressSameExecutionStep.IMCExceptionMemoryStoreAddressSameExecutionStep.store_address80
       choices samples initial before after records Init Along Branch Old Run Link Eval).
     split;first exact(IMCExceptionMemoryCheckedStep.IMCExceptionMemoryCheckedStep.read_width81
       choices samples initial before after records Init Along Branch Run Link Eval).
     exact(IMCExceptionMemoryLoadAddressSameExecutionStep.IMCExceptionMemoryLoadAddressSameExecutionStep.load_address82
       choices samples initial before after records Init Along Branch Old Run Link Eval).
Qed.

Theorem at_successor before after records :
 history before records -> step before after ->
 (lo_assert_backend_wbu_checker_assert_52_45 choices (checked_phase after) (states choices after) /\
  registers after /\ events after /\ memory after) \/
 pending choices samples initial (cycle choices after).
Proof.
 move=>Run [Link Eval].
 have F:observed_canonical choices samples initial :=
   supplies_component_boundary choices samples initial Format.
 have [Post|Miss]:=all_successors choices samples initial Init Along Legal Startup Net Div F
   before records Run after (conj Link Eval);last by right.
 have [Prior|Miss]:prior before \/ pending choices samples initial (cycle choices before).
 { case Active:(is_zero(Store.acc 1297%num(wires before)));last by left;move=>C;rewrite Active in C.
   have Positive:0<cycle choices before.
   { rewrite /wires (IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_core_word
        choices initial whole before records Startup Run) in Active.
     move: Active. by case: (cycle choices before). }
   have [[Ongoing _]|Miss]:=positive choices samples initial Init Along Legal Startup Net Div F
     before records Run Positive;last by right.
   left. by move=>_. }
 - left. exact(successful before after records Run (conj Link Eval) Prior Post).
 - right. destruct Miss as [e [b [a [r [H [X [Y [Pre [Reason Bound]]]]]]]]].
   exists e,b,a,r. split;first exact H. split;first exact X. split;first exact Y.
   split;first exact Pre. split;first exact Reason.
   rewrite (EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle _ _ _ _ _ _ Link).
   exact(Nat.le_trans _ _ _ Bound (Nat.le_succ_diag_r _)).
Qed.
End Run.
End IMCExceptionPointAssertions.
