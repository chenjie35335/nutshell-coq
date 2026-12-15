From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require ActualReferenceReset
 ReferenceSupervisorCSRIMCLegalZeroStep MscratchPhaseControl.
From NutProof Require IMCExceptionStatusEndpoints IMCExceptionPageGate IMCExceptionSupervisorPorts
 IMCExceptionSavedReset IMCExceptionSupervisorTval IMCExceptionTrapRetiming
 IMCExceptionReferenceTVal IMCExceptionDelayedCSR IMCExceptionEventComparison.

From NutProof Require IMCExceptionCSRRun.
From NutProof Require IMCExceptionCSRChecks.
Module IMCExceptionSupervisorRun.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionTrapRetiming.IMCExceptionTrapRetiming.
Import IMCExceptionSavedReset.IMCExceptionSavedReset.
Import IMCExceptionReferenceTVal.IMCExceptionReferenceTVal.
Import IMCExceptionStatusEndpoints.IMCExceptionStatusEndpoints.
Local Notation kind := DUTTValCSRBindings.DUTTValCSRBindings.STVal.
Local Notation tag := (Tval kind).
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module TE.vtyp Store.acc.

Definition maintained {choices} (p:point choices) :=
 let v:=actual choices p in
 paired tag (lane_store v) (LoCircuit.LoCircuit.next_registers (view_state v)).

(* Only the STVal component of the delayed observation is needed. *)
Lemma original_stval {choices phase prev input st} (v:edge_view choices phase prev input st) :
 paired tag (lane_store v) (LoCircuit.LoCircuit.next_registers (view_state v)) ->
 is_zero (Store.acc 8902%num (lane_store v))=true ->
 lo_assert_backend_wbu_checker_assert_73_24 choices phase st.
Proof.
 move=>Pair Reset.
 have [RS _]:=IMCExceptionReferenceTVal.IMCExceptionReferenceTValNext.reset_clear v Reset.
 have [WS _]:=ports v.
 change (Store.acc 41872%num (lane_store v)=low 64 (Store.acc 9653%num
    (LoCircuit.LoCircuit.next_registers (view_state v)))) in Pair.
 apply (IMCExceptionDelayedCSR.IMCExceptionDelayedCSR.from_delayed v
   IMCExceptionEventComparison.IMCExceptionEventComparison.STVal ltac:(left; reflexivity)).
 change (low 64 (Store.acc 41872%num (lane_store v))=Store.acc 8960%num (lane_store v)).
 by rewrite Pair RS WS !(low_low _ (leqnn 64)).
Qed.

(* In the event arm 14872 selects the software result when delegation
   is off. Both arms of 14810 then preserve the same old supervisor word. *)
Lemma reference_preserve {choices phase prev input st} (v:edge_view choices phase prev input st) :
 let w:=lane_store v in
 is_zero (Store.acc 8902%num w)=true ->
 is_zero (Store.acc 14872%num w)=true ->
 (is_zero (Store.acc 9772%num w)=false -> no_csr_instruction w) ->
 Store.acc 9653%num (LoCircuit.LoCircuit.next_registers (view_state v))=
 low 64 (Store.acc 9653%num w).
Proof.
 cbv zeta. move=>Reset Machine NoCSR.
 have [RS _]:=IMCExceptionReferenceTVal.IMCExceptionReferenceTValNext.reset_clear v Reset.
 rewrite RS (proj1 (ports v))
   (mux v 39 14562%num 9772%num 14643%num 14642%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl).
 case Valid:(is_zero (Store.acc 9772%num (lane_store v))).
 - by rewrite (proj1 (old_values v)) !(low_low _ (leqnn 64)).
 rewrite (mux v 36 14643%num 14810%num 14816%num 14815%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
   (mux v 46 14816%num 14872%num 14878%num 14815%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
   Machine (proj1 (software v (NoCSR Valid))) (proj1 (old_values v)).
 by case:(is_zero (Store.acc 14810%num (lane_store v))); rewrite !(low_low _ (leqnn 64)).
Qed.

Section History.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq (VarOrder.T*seq bits)) (initial:LoCircuit.LoCircuit.circuit_state).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let reset_sample:=head (LoCircuit.LoCircuit.zero_sample lo_module_0_ports) whole.
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
 1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial.
Hypothesis Legal:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole.
Hypothesis Startup:IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole.
Local Notation run := (LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole).
Local Notation followed := (link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole).
Local Notation wires := (fun p=>lane_store (actual choices p)).
Local Notation saved := (fun p=>LoCircuit.LoCircuit.next_registers (view_state (actual choices p))).
Local Notation later := (IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
 choices initial whole).
Local Notation legal_ports := (IMCExceptionSupervisorPorts.IMCExceptionSupervisorPorts.legal_ports
 choices reset_sample initial whole Init Legal).

(* The two machines preserve their supervisor registers separately.
   Their exception and commit decisions need not be synchronized. *)
Theorem dut_hold current records :
 run current records -> 0<cycle choices current ->
 Store.acc 41871%num (saved current)=low 64 (Store.acc 41871%num (wires current)).
Proof.
 move=>Run Positive.
 have Clear:=later current records Startup Run Positive.
 have Reset:is_zero (Store.acc 41544%num (wires current))=true
   by rewrite (MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal (actual choices current)).
 have [Base _]:=legal_ports current records Run.
 have [_ NoPage]:=IMCExceptionPageGate.IMCExceptionPageGate.actual_no_page
    choices samples initial current records Init Legal Run.
 have Nondeleg:=IMCExceptionCSRRun.IMCExceptionCSRRun.actual_imc_deleg_s_zero
    choices reset_sample initial whole Init Legal current records Run.
 exact (IMCExceptionSupervisorTval.IMCExceptionSupervisorTval.preserve
   (actual choices current) Reset Base NoPage Nondeleg).
Qed.

Theorem reference_hold current records :
 run current records -> 0<cycle choices current ->
 Store.acc 9653%num (saved current)=low 64 (Store.acc 9653%num (wires current)).
Proof.
 move=>Run Positive.
 have Clear:=later current records Startup Run Positive.
 have Reset:is_zero (Store.acc 8902%num (wires current))=true
   by rewrite (ActualReferenceReset.ActualReferenceReset.reference_reset_equal (actual choices current)).
 have [_ NoCSR]:=legal_ports current records Run.
 have Medeleg:=IMCExceptionCSRRun.IMCExceptionCSRRun.reference_zero
   choices reset_sample initial whole Init Legal current records Run DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MEDeleg.
 have Machine:=ReferenceSupervisorCSRIMCLegalZeroStep.ReferenceSupervisorCSRIMCLegalZeroStep.delegation_zero
   (actual choices current) Medeleg.
 exact (reference_preserve (actual choices current) Reset Machine NoCSR).
Qed.

(* Strengthen the induction to keep the live register, its delayed copy,
   and the two next states independently zero. The previous edge need not
   be quiet, and no history of matched exceptions is used. *)
Definition zero_state (p:point choices) : Prop :=
 Store.acc 41871%num (wires p)=zeros 64 /\
 Store.acc 41872%num (wires p)=zeros 64 /\
 Store.acc 41871%num (saved p)=zeros 64 /\
 Store.acc 9653%num (saved p)=zeros 64.

Theorem stable current records : run current records -> zero_state current.
Proof.
 move=>Run.
 induction Run as [rst input s0 first Initialize Eval Prefix Trace|before after rs Past IH Link Eval].
 - have Start:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.first
     choices initial whole rst input s0 first Initialize Eval Prefix Trace.
   have Hot:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_cycle0_hot
     choices initial whole _ _ Startup Start Logic.eq_refl.
   change (is_zero (Store.acc 1297%num (lane_store first))=false) in Hot.
   have DReset:is_zero (Store.acc 41544%num (lane_store first))=false
     by rewrite (MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal first).
   have RReset:is_zero (Store.acc 8902%num (lane_store first))=false
     by rewrite (ActualReferenceReset.ActualReferenceReset.reference_reset_equal first).
   exact (conj (initial_dut first Initialize tag false)
     (conj (initial_dut first Initialize tag true)
       (conj (dut_reset first tag DReset) (reference_reset first tag RReset)))).
 - have Step:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Past Link Eval.
   have Positive:0<cycle choices after by destruct Link; reflexivity.
   have D:=dut_hold after _ Step Positive.
   have R:=reference_hold after _ Step Positive.
   have [Old [_ [DNext RNext]]]:=IH.
   destruct Link as [k older i0 s0 i1 s1 tok origin captured queued credit pending buffered v0 v1 Actual Prefix Trace].
   have Carry:Store.acc 41871%num (lane_store v1)=zeros 64
     :=Logic.eq_trans (dut_carry v0 v1 tag false) DNext.
   have Reference:Store.acc 9653%num (lane_store v1)=zeros 64
     :=Logic.eq_trans (ref_carry v0 v1 tag) RNext.
   have Delay:=one_edge v0 v1 tag.
   change (Store.acc 41872%num (lane_store v1)=low 64 (Store.acc 41871%num (lane_store v0))) in Delay.
   cbn [point_of actual] in Old, D, R.
   rewrite Old in Delay. rewrite Carry in D. rewrite Reference in R.
   exact (conj Carry (conj Delay (conj D R))).
Qed.

Theorem maintained_at_point current records : run current records -> maintained current.
Proof.
 move=>Run. have [_ [Delayed [_ Ref]]]:=stable current records Run.
 change (Store.acc 41872%num (wires current)=low 64 (Store.acc 9653%num (saved current))).
 by rewrite Delayed Ref.
Qed.

Lemma advance ex before after records wb_records next_records :
 run ex records -> run before wb_records -> run after next_records ->
 followed ex before -> followed before after -> maintained before -> maintained after.
Proof. move=>_ _ Run _ _ _. exact (maintained_at_point after next_records Run). Qed.

Theorem successors current records :
 run current records -> forall after, followed current after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle (cycle choices after))
    1 [::lo_module_0] 0%num [::] (states choices current) (inputs choices after) false=Some (states choices after) ->
 maintained after.
Proof.
 move=>Run after Link Eval.
 exact (maintained_at_point after _
   (LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Run Link Eval)).
Qed.

Theorem original_at_point current records :
 run current records ->
 lo_assert_backend_wbu_checker_assert_73_24 choices
    (LoFormalExpr.LoFormalExpr.Cycle (cycle choices current)) (states choices current).
Proof.
 move=>Run. have [_ [Delayed [_ Ref]]]:=stable current records Run.
 apply (IMCExceptionEventComparison.IMCExceptionEventComparison.original_from_enabled
    (actual choices current) IMCExceptionEventComparison.IMCExceptionEventComparison.STVal).
 move=>Enabled.
 have Clear:=IMCExceptionCSRChecks.IMCExceptionCSRChecks.enabled_reference_reset_clear
    (actual choices current) IMCExceptionCSRChecks.IMCExceptionCSRChecks.STVal Enabled.
 have [Port _]:=IMCExceptionReferenceTVal.IMCExceptionReferenceTValNext.reset_clear
   (actual choices current) Clear.
 change (Store.acc 8491%num (wires current)=Store.acc 8960%num (wires current)).
 rewrite (IMCExceptionDelayedCSR.IMCExceptionDelayedCSR.route_8491 (actual choices current)) Delayed.
 exact (Logic.eq_trans (Logic.eq_sym Ref) Port).
Qed.
End History.

Theorem generated_assert24 choices samples result :
 generated_lo_run choices samples=Some result -> supported_run choices samples ->
 lo_assert_backend_wbu_checker_assert_73_24 choices
   (LoFormalCircuit.LoFormalCircuit.observation_phase samples) (LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support.
 have [initial [Initialize Execute]]:=LoRunPrefixSamples.LoRunPrefixSamples.successful_run_exact_samples
   choices 0%num [::lo_module_0] lo_module_0_ports lo_module_0_stmts samples result x0_top_lookup Run.
 have [Legal Startup]:=Support initial Initialize.
 have Count:=IMCExceptionCSRChecks.IMCExceptionCSRChecks.sample_count samples.
 case Samples:(LoRunPrefixSamples.LoRunPrefixSamples.samples samples)=>[|sample tail] in Execute.
 - rewrite Samples /= in Count.
   cbn[LoFormalCircuit.LoFormalCircuit.execute_samples] in Execute. injection Execute as Same.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase samples=LoFormalExpr.LoFormalExpr.Initial
     by unfold LoFormalCircuit.LoFormalCircuit.observation_phase; rewrite -Count.
   rewrite Phase -Same.
   exact (IMCExceptionCSRChecks.IMCExceptionCSRChecks.original_initial choices _ initial IMCExceptionCSRChecks.IMCExceptionCSRChecks.STVal Initialize).
 - rewrite Samples /= in Count.
   have Prefix:LoRunPrefixSamples.LoRunPrefixSamples.samples samples=(sample::tail)++[::]
     by rewrite Samples cats0.
   have [current [records [History [State Cycle]]]]:=LoadSynchronizedReceiptRunSlim.LoadSynchronizedReceiptRunSlim.execute_prefix
     choices samples initial sample tail [::] (LoCircuit.LoCircuit.final_state result) Prefix Initialize Execute.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase samples=LoFormalExpr.LoFormalExpr.Cycle (cycle choices current).
   { unfold LoFormalCircuit.LoFormalCircuit.observation_phase. by rewrite -Count Cycle. }
   rewrite Phase -State.
   exact (original_at_point choices samples initial Initialize Legal Startup current records History).
Qed.
Print Assumptions original_stval.
Print Assumptions reference_preserve.
Print Assumptions dut_hold.
Print Assumptions reference_hold.
Print Assumptions stable.
Print Assumptions maintained_at_point.
Print Assumptions advance.
Print Assumptions successors.
Print Assumptions original_at_point.
Print Assumptions generated_assert24.
End IMCExceptionSupervisorRun.
