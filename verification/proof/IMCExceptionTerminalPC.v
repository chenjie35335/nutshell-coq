From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require IMStrictLinkedCheckerWindow PC45ActualEnable.
From NutProof Require IMCExceptionPriorPC IMCExceptionTerminalEvents IMCExceptionTerminalPayload.
Module IMCExceptionTerminalPC.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionJointIteration.IMCExceptionJointIteration.
Import IMCExceptionObservedRun.IMCExceptionObservedRun.
Import IMCExceptionPriorPC.IMCExceptionPriorPC.
Import IMCExceptionTerminalEvents.IMCExceptionTerminalEvents.
Local Opaque Store.acc TE.vtyp lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.

Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices) (samples:seq(VarOrder.T*seq bits)).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let bound:=Nat.pred(LoFormalCircuit.LoFormalCircuit.input_count samples).
Hypothesis Law:pc_conditions choices samples.
Hypothesis Earlier:earlier_events choices samples.
Hypothesis Last:IMCExceptionTerminalPayload.IMCExceptionTerminalPayload.payload_input choices samples true.

Lemma from_outcomes phase st:
 outcomes choices samples phase st -> lo_assert_backend_wbu_checker_assert_90_7 choices phase st.
Proof. move=>[_ [_ [_ [PC _]]]]. exact PC. Qed.

(* Only the previous owners need matched transitions. This owner's
   reported PC precedes the choice of its own trap cause. *)
Lemma point_pc7 initial current records :
 initialized choices samples initial ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 cycle choices current=bound ->
 lo_assert_backend_wbu_checker_assert_90_7 choices (LoFormalExpr.LoFormalExpr.Cycle(cycle choices current))(states choices current).
Proof.
 move=>Init Run Final. have [Along Facts]:=Law.
 have [Legal [Startup [_ [Format Net]]]]:=Facts initial Init.
 destruct Run as [rst input s0 first Initialize Eval P Trace|before after rs Past Link E].
 - have Start:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.first
     choices initial whole rst input s0 first Initialize Eval P Trace.
   have Hot:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_cycle0_hot _ _ _ _ _ Startup Start Logic.eq_refl.
   exact(from_outcomes _ _ (first_outcomes choices samples initial input s0 first Init Hot)).
 - have EarlierNow:=Earlier. unfold earlier_events in EarlierNow.
   unfold bound in Final.
   rewrite -Final (EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle _ _ _ _ _ _ Link) in EarlierNow.
   have Cut:cycle choices before=earlier_cycle samples.
   { by rewrite /earlier_cycle -Final (EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle _ _ _ _ _ _ Link). }
   have Prior:=prior_from_inputs choices samples Law initial before rs Init Past Cut EarlierNow.
   have Future:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Past Link E.
   have Clear:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
     choices initial whole after _ Startup Future ltac:(destruct Link;reflexivity).
   have Raw:is_zero(Store.acc 9772%num(wires after))=false ->
     Store.acc 8601%num(wires after)=Store.acc 14718%num(wires after).
   { move=>Valid. exact(proj2(IMCExceptionPointAssertions.IMCExceptionPointAssertions.observed_pc
       choices samples initial Net Format before after rs Past (conj Link E) Prior
       (PC45ActualEnable.PC45ActualEnable.actual_enable (actual choices after) Valid Clear))). }
   destruct Past as [rst input s0 first Initialize Eval P Trace|ex before rs Past L0 E0].
   + have Start:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.first
       choices initial whole rst input s0 first Initialize Eval P Trace.
     have Hot:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_cycle0_hot _ _ _ _ _ Startup Start Logic.eq_refl.
     have [second [Same _]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ Link.
     have [_ [Empty Sync]]:=IMCExceptionEventStartup.IMCExceptionEventStartup.first_delay first second Hot.
     rewrite Same in Empty,Sync.
     apply(IMCExceptionSyncedEvents.IMCExceptionSyncedEvents.payload (actual choices after) Sync
       IMCExceptionEventCases.IMCExceptionEventCases.PC7).
     move=>_ _ Valid _. by rewrite Empty in Valid.
   + have Support:IMCExceptionStatusEndpoints.IMCExceptionStatusEndpoints.supported_run choices samples.
     { move=>start Begin. have [L [S _]]:=Facts start Begin. exact(conj L S). }
     have [Sync|[Valid [_ Cause]]]:=IMCExceptionTerminalPayload.IMCExceptionTerminalPayload.classify
       choices samples Support true initial ex before after rs Last Init Past (conj L0 E0) (conj Link E) Final.
     * apply(IMCExceptionSyncedEvents.IMCExceptionSyncedEvents.payload (actual choices after) Sync
         IMCExceptionEventCases.IMCExceptionEventCases.PC7).
       move=>_ _ Valid Event.
       exact(IMCExceptionTerminalOwner.IMCExceptionTerminalOwner.same_pc
         choices samples initial ex before after L0 Link Valid (Raw Valid) (or_introl Event)).
     * apply(IMCExceptionEventComparison.IMCExceptionEventComparison.original_from_enabled
         (actual choices after) IMCExceptionEventComparison.IMCExceptionEventComparison.ProgramCounter).
       move=>_. apply(IMCExceptionTerminalOwner.IMCExceptionTerminalOwner.same_pc
         choices samples initial ex before after L0 Link Valid (Raw Valid)).
       destruct Cause as [Event|[_ Zero]];[by left|by right].
Qed.
Theorem generated_pc7 result :
 generated_lo_run choices samples=Some result ->
 lo_assert_backend_wbu_checker_assert_90_7 choices (LoFormalCircuit.LoFormalCircuit.observation_phase samples) (LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run.
 have [initial [Initialize Execute]]:=LoRunPrefixSamples.LoRunPrefixSamples.successful_run_exact_samples
   choices 0%num [::lo_module_0] lo_module_0_ports lo_module_0_stmts samples result OriginalX0Assertion.x0_top_lookup Run.
 have Init:initialized choices samples initial:=Initialize.
 have Count:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count samples.
 case Samples:(LoRunPrefixSamples.LoRunPrefixSamples.samples samples)=>[|sample tail] in Execute.
 - rewrite Samples in Count. cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]in Execute. injection Execute as Same.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase samples=LoFormalExpr.LoFormalExpr.Initial
     by unfold LoFormalCircuit.LoFormalCircuit.observation_phase;rewrite -Count.
   rewrite Phase -Same. exact(from_outcomes _ _ (initial_outcomes choices samples initial Init)).
 - rewrite Samples in Count. have Prefix:LoRunPrefixSamples.LoRunPrefixSamples.samples samples=(sample::tail)++[::]by rewrite Samples cats0.
   have [current [records [Execution [State Cycle]]]]:=LoadSynchronizedReceiptRunSlim.LoadSynchronizedReceiptRunSlim.execute_prefix
     choices samples initial sample tail [::] (LoCircuit.LoCircuit.final_state result) Prefix Init Execute.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase samples=LoFormalExpr.LoFormalExpr.Cycle(cycle choices current).
   { unfold LoFormalCircuit.LoFormalCircuit.observation_phase. by rewrite -Count Cycle. }
   rewrite Phase -State. apply(point_pc7 initial current records Init Execution).
   by rewrite /bound -Count Cycle.
Qed.
End Run.
End IMCExceptionTerminalPC.
