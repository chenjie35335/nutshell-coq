From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require OriginalGPRPolicyConditional LoadSynchronizedReceiptRunSlim IMEventEnableObservation ActualReferenceReset IMStrictLinkedCheckerWindow IMStartupResetExecutionDomain.
From NutProof Require IMCExceptionTerminalQuiet IMCExceptionTerminalOrdinary IMCExceptionTerminalOwner IMCExceptionSyncedEvents IMCExceptionEventStartup
 IMCExceptionStatusEndpoints IMCExceptionStatusRun IMCExceptionCapturedOwner IMCExceptionAccessEvent
 IMCExceptionReferenceOriginScope IMCExceptionDUTOnly.
Module IMCExceptionTerminalEvents.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionDUTOnly.IMCExceptionDUTOnly.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionTerminalOwner.IMCExceptionTerminalOwner.
Import IMCExceptionStatusEndpoints.IMCExceptionStatusEndpoints.
Import IMCExceptionReferenceOriginPartition.IMCExceptionReferenceOriginPartition.
Import IMCExceptionEventHistory.IMCExceptionEventHistory.
Local Opaque lo_module_0_stmts lo_module_0_ports LoFormalCircuit.LoFormalCircuit.eval_module Store.acc TE.vtyp.

(* Only the last observed valid instruction matters.  Its upper half and
   the entire earlier sequence may include any legal IMC words.  The new
   case covers C.EBREAK outright and unhandled HINTs at an IAF site. *)
Definition compressed_row (d r:Store.t) :=
 low 16(Store.acc 9773%num r)=from_nat 16 36866 \/
 (omitted_word(Store.acc 9773%num r) /\ is_zero(Store.acc 41530%num d)=false).
Lemma terminal_split d r:
 compressed_row d r -> omitted_word(Store.acc 9773%num r) /\
 (low 16(Store.acc 9773%num r)=from_nat 16 36866 \/ is_zero(Store.acc 41530%num d)=false).
Proof.
 move=>[Break|[Omitted Access]];last exact(conj Omitted (or_intror Access)).
 split;last exact(or_introl Break).
 left. change(RVCInstructionPatterns.RVCInstructionPatterns.class_guard 28 (low 32 (low 16(Store.acc 9773%num r)))=true).
 rewrite Break. vm_compute;reflexivity.
Qed.
Definition terminal_row (d r:Store.t) :=
 IMCExceptionTerminalQuiet.IMCExceptionTerminalQuiet.quiet_row d r \/
 (compressed_row d r \/ IMCExceptionTerminalOrdinary.IMCExceptionTerminalOrdinary.terminal_ordinary d r).
Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices) (samples:seq(VarOrder.T*seq bits)).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let reset_sample:=head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)whole.
Let bound:=Nat.pred(LoFormalCircuit.LoFormalCircuit.input_count samples).
Definition terminal_init initial :=
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
 1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial.
Definition terminal_input :=
 forall initial,terminal_init initial ->
 forall ex before after records,
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole ex records ->
 terminal_edge choices samples initial ex before -> terminal_edge choices samples initial before after ->
 cycle choices after=bound ->
 is_zero(Store.acc 9772%num(wires after))=false ->terminal_row (wires ex) (wires after).
Definition terminal_fields phase st:=
 lo_assert_backend_wbu_checker_assert_91_6 choices phase st /\
 lo_assert_backend_wbu_checker_assert_87_10 choices phase st.
Definition early_fields phase st:=terminal_fields phase st /\
 lo_assert_backend_wbu_checker_assert_89_8 choices phase st.
Lemma first_pair initial input st (view:edge_view choices (LoFormalExpr.LoFormalExpr.Cycle 0) initial input st):
 is_zero(Store.acc 1297%num(lane_store view))=false ->
 early_fields (LoFormalExpr.LoFormalExpr.Cycle 0) st.
Proof.
 move=>Hot.
 have Event:forall k,IMCExceptionEventComparison.IMCExceptionEventComparison.original
   (IMCExceptionEventCases.IMCExceptionEventCases.mapped k) choices (LoFormalExpr.LoFormalExpr.Cycle 0) st.
 { move=>k. apply(IMCExceptionEventCases.IMCExceptionEventCases.cases view k).
   by rewrite (ActualReferenceReset.ActualReferenceReset.reference_reset_equal view) Hot. }
 split;last exact(Event IMCExceptionEventCases.IMCExceptionEventCases.Cause8).
 exact(conj (Event IMCExceptionEventCases.IMCExceptionEventCases.Instruction6)
    (Event IMCExceptionEventCases.IMCExceptionEventCases.Valid10)).
Qed.
Lemma bubble (after:point choices):
 synced(wires after) -> is_zero(Store.acc 9772%num(wires after))=true ->
 terminal_fields (LoFormalExpr.LoFormalExpr.Cycle(cycle choices after))(states choices after).
Proof.
 move=>Sync Empty. split;last exact(IMCExceptionSyncedEvents.IMCExceptionSyncedEvents.valid (actual choices after) Sync).
 apply(IMCExceptionSyncedEvents.IMCExceptionSyncedEvents.payload (actual choices after) Sync
    IMCExceptionEventCases.IMCExceptionEventCases.Instruction6).
 move=>_ _ Valid _. unfold wires in Empty. by rewrite Empty in Valid.
Qed.

Hypothesis Supported:supported_run choices samples.
Hypothesis Last:terminal_input.

Lemma invalid initial ex before after records:
 terminal_init initial ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole ex records ->
 terminal_edge choices samples initial ex before ->terminal_edge choices samples initial before after ->
 is_zero(Store.acc 9772%num(wires after))=true -> synced(wires after).
Proof.
 move=>Init Run [L0 E0] [L1 E1] Valid.
 have [_ Startup]:=Supported initial Init.
 have [Legal _]:=Supported initial Init.
 have WB:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Run L0 E0.
 have Core:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
     choices initial whole before _ Startup WB ltac:(destruct L0;reflexivity).
   have [middle [obs [M O]]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.two_views
     _ _ _ _ _ _ L0 L1.
   have Quiet:wb_event before=false.
   { case Delayed:(wb_event before);last reflexivity.
     have [Positive [Live [Flush [Fault Capture]]]]:=IMCExceptionCapturedOwner.IMCExceptionCapturedOwner.recovered
       choices reset_sample initial whole Init Legal Startup ex before records Run L0 Delayed.
     have Ready:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
       choices initial whole ex records Startup Run Positive.
     unfold wires in Capture,Flush,Valid.
     rewrite -O (IMCExceptionFaultOwnerCommit.IMCExceptionFaultOwnerCommit.commit_slot (actual choices ex) middle obs)
       M Core Ready -(IMCExceptionFaultOwnerPayload.IMCExceptionFaultOwnerPayload.flush_alias (actual choices ex)) Flush Capture in Valid.
     discriminate Valid. }
   have Sync:synced(wires after).
   { rewrite /synced Valid. move=>_. rewrite /wires -O
     (IMCExceptionEventDelay.IMCExceptionEventDelay.wb_to_checker (actual choices ex) middle obs) M Core.
   unfold wb_event,wires in Quiet. by rewrite Quiet. }
 exact Sync.
Qed.

Lemma pair initial ex before after records:
 terminal_init initial ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole ex records ->
 terminal_edge choices samples initial ex before ->terminal_edge choices samples initial before after ->
 cycle choices after=bound ->
 synced(wires after) /\ terminal_fields (LoFormalExpr.LoFormalExpr.Cycle(cycle choices after))(states choices after).
Proof.
 move=>Init Run [L0 E0] [L1 E1] Final.
 have [Legal Startup]:=Supported initial Init.
 have WB:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Run L0 E0.
 case Valid:(is_zero(Store.acc 9772%num(wires after))).
 - have Sync:=invalid initial ex before after records Init Run (conj L0 E0) (conj L1 E1) Valid.
   exact(conj Sync (bubble after Sync Valid)).
 - have Check:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ WB L1 E1.
   have Machine:=IMCExceptionStatusRun.IMCExceptionStatusRun.reference_machine choices samples initial Init Legal Startup
     after _ Check ltac:(destruct L1;reflexivity).
   have Sync:synced(wires after).
   { destruct(Last initial Init ex before after records Run (conj L0 E0) (conj L1 E1) Final Valid)
        as [Quiet|Cases].
     - exact(IMCExceptionTerminalQuiet.IMCExceptionTerminalQuiet.quiet choices samples initial
         Init Legal Startup ex before after records Run (conj L0 E0)(conj L1 E1) Valid Quiet).
     - have [Event Raised]: Store.acc 8462%num(wires after)=[::true] /\
         Store.acc 14810%num(wires after)=[::true].
       { destruct Cases as [Compressed|Ordinary].
         - have [Omitted Trigger]:=terminal_split _ _ Compressed.
           split;last exact(proj1(IMCExceptionReferenceOriginScope.IMCExceptionReferenceOriginScope.omitted_event
              (actual choices after) Machine Valid Omitted)).
           destruct Trigger as [Break|Access].
           + exact(proj1(compressed_event choices samples initial Init ex before after L0 L1 Valid Break)).
           + exact(IMCExceptionAccessEvent.IMCExceptionAccessEvent.observed choices initial whole ex before after L0 L1 Valid Access).
         - exact(IMCExceptionTerminalOrdinary.IMCExceptionTerminalOrdinary.terminal_events
             choices samples initial Init Legal Startup ex before after records Run L0 L1 Machine Valid Ordinary). }
       exact(IMCExceptionEventHistory.IMCExceptionEventHistory.active (actual choices after) Event Valid Raised). }
   split;first exact Sync. split;last exact(IMCExceptionSyncedEvents.IMCExceptionSyncedEvents.valid (actual choices after) Sync).
   apply(IMCExceptionSyncedEvents.IMCExceptionSyncedEvents.payload (actual choices after) Sync
     IMCExceptionEventCases.IMCExceptionEventCases.Instruction6).
   move=>_ _ _ High. exact(same_instruction choices samples initial ex before after L0 L1 Valid Machine High).
Qed.

Section Target.
Variable target:LoFormalExpr.LoFormalExpr.formal_phase -> LoCircuit.LoCircuit.circuit_state -> Prop.
Hypothesis early:forall phase st,early_fields phase st -> target phase st.
Hypothesis window:forall initial ex before after records,
 terminal_init initial ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole ex records ->
 terminal_edge choices samples initial ex before ->terminal_edge choices samples initial before after ->
 cycle choices after=bound ->
 target (LoFormalExpr.LoFormalExpr.Cycle(cycle choices after))(states choices after).

Lemma point_from_window initial current records :
 terminal_init initial ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 cycle choices current=bound ->
 target (LoFormalExpr.LoFormalExpr.Cycle(cycle choices current))(states choices current).
Proof.
 move=>Init Run Final. have [_ Startup]:=Supported initial Init.
 destruct Run as [rst input s0 first Initialize Eval P Trace|before after rs Past Link E].
 - have Start:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.first
     choices initial whole rst input s0 first Initialize Eval P Trace.
   have Hot:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_cycle0_hot _ _ _ _ _ Startup Start Logic.eq_refl.
   apply early. exact(first_pair initial input s0 first Hot).
 - destruct Past as [rst input s0 first Initialize Eval P Trace|ex before rs Past L0 E0].
   + have Start:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.first
       choices initial whole rst input s0 first Initialize Eval P Trace.
     have Hot:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_cycle0_hot _ _ _ _ _ Startup Start Logic.eq_refl.
     have [second [Same _]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ Link.
     have [_ [Empty Sync]]:=IMCExceptionEventStartup.IMCExceptionEventStartup.first_delay first second Hot.
     rewrite Same in Empty,Sync. apply early. split.
     * apply (bubble after);first exact Sync. by rewrite /wires Empty.
     * apply(IMCExceptionSyncedEvents.IMCExceptionSyncedEvents.payload (actual choices after) Sync
         IMCExceptionEventCases.IMCExceptionEventCases.Cause8).
       move=>_ _ Valid _. by rewrite Empty in Valid.
   + exact(window initial ex before after rs Init Past (conj L0 E0) (conj Link E) Final).
Qed.

Theorem generated_from_window result :
 generated_lo_run choices samples=Some result ->
 target (LoFormalCircuit.LoFormalCircuit.observation_phase samples) (LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run.
 have [initial [Initialize Execute]]:=LoRunPrefixSamples.LoRunPrefixSamples.successful_run_exact_samples
   choices 0%num [::lo_module_0] lo_module_0_ports lo_module_0_stmts samples result OriginalX0Assertion.x0_top_lookup Run.
 have Init:terminal_init initial:=Initialize.
 have Count:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count samples.
 case Samples:(LoRunPrefixSamples.LoRunPrefixSamples.samples samples)=>[|sample tail] in Execute.
 - rewrite Samples in Count. cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]in Execute. injection Execute as Same.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase samples=LoFormalExpr.LoFormalExpr.Initial
     by unfold LoFormalCircuit.LoFormalCircuit.observation_phase;rewrite -Count.
   rewrite Phase -Same. apply early. split;last exact(
     IMEventEnableObservation.IMEventEnableObservation.original_initial choices _ initial IMEventEnableObservation.IMEventEnableObservation.Cause8 Init).
   split.
   + exact(IMEventEnableObservation.IMEventEnableObservation.original_initial choices _ initial IMEventEnableObservation.IMEventEnableObservation.Instruction6 Init).
   + exact(IMEventEnableObservation.IMEventEnableObservation.original_initial choices _ initial IMEventEnableObservation.IMEventEnableObservation.Valid10 Init).
 - rewrite Samples in Count. have Prefix:LoRunPrefixSamples.LoRunPrefixSamples.samples samples=(sample::tail)++[::]by rewrite Samples cats0.
   have [current [records [Execution [State Cycle]]]]:=LoadSynchronizedReceiptRunSlim.LoadSynchronizedReceiptRunSlim.execute_prefix
     choices samples initial sample tail [::] (LoCircuit.LoCircuit.final_state result) Prefix Init Execute.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase samples=LoFormalExpr.LoFormalExpr.Cycle(cycle choices current).
   { unfold LoFormalCircuit.LoFormalCircuit.observation_phase. by rewrite -Count Cycle. }
   rewrite Phase -State. apply(point_from_window initial current records Init Execution).
   by rewrite /bound -Count Cycle.
Qed.
End Target.

Theorem generated_terminal result :
 generated_lo_run choices samples=Some result ->
 terminal_fields (LoFormalCircuit.LoFormalCircuit.observation_phase samples) (LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run.
 refine(generated_from_window terminal_fields (fun _ _ H=>proj1 H) _ result Run).
 move=>initial ex before after records Init Past A B Final.
 exact(proj2(pair initial ex before after records Init Past A B Final)).
Qed.
End Run.
End IMCExceptionTerminalEvents.
