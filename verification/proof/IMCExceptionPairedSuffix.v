From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require MTrapCSRAssertionInitial TValCSRAssertionInitial EXMemoryReportExecutionAncestorFacts.
From NutProof Require IMCExceptionTerminalEvents IMCExceptionSavedStartup.
Module IMCExceptionPairedSuffix.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionDUTOnly.IMCExceptionDUTOnly.
Import IMCExceptionTerminalQuiet.IMCExceptionTerminalQuiet.
Import IMCExceptionStatusEndpoints.IMCExceptionStatusEndpoints.
Import IMCExceptionTerminalEvents.IMCExceptionTerminalEvents.
Import IMCExceptionTrapRetiming.IMCExceptionTrapRetiming.
Import IMCExceptionSavedStartup.IMCExceptionSavedStartup.
Import IMCExceptionSavedReset.IMCExceptionSavedReset.
Local Opaque lo_module_0_stmts Store.acc TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.

Definition original tag choices phase st :=
 match tag with
 | Machine k=>MTrapCSRAssertionObservation.MTrapCSRAssertionObservation.original k choices phase st
 | Tval k=>TValCSRAssertionObservation.TValCSRAssertionObservation.original k choices phase st
 end.

Lemma initial_tag tag choices reset_inputs initial :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
   1 [::lo_module_0] 0%num [::] [::] reset_inputs true=Some initial ->
 original tag choices LoFormalExpr.LoFormalExpr.Initial initial.
Proof.
 move=>Init. destruct tag as [k|k].
 - exact(MTrapCSRAssertionInitial.MTrapCSRAssertionInitial.original_initial choices _ initial k Init).
 - exact(TValCSRAssertionInitial.TValCSRAssertionInitial.original_initial choices _ initial k Init).
Qed.
Lemma reset_tag tag {choices reset_inputs initial input st}
 (first:edge_view choices (LoFormalExpr.LoFormalExpr.Cycle 0) initial input st) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
   1 [::lo_module_0] 0%num [::] [::] reset_inputs true=Some initial ->
 is_zero(Store.acc 1297%num(lane_store first))=false ->
 original tag choices (LoFormalExpr.LoFormalExpr.Cycle 0) st.
Proof.
 move=>Init Reset.
 have Cold:is_zero(Store.acc 8902%num(lane_store first))=false
     by rewrite (ActualReferenceReset.ActualReferenceReset.reference_reset_equal first).
 destruct tag as [k|k].
 - apply(MTrapCSRAssertionObservation.MTrapCSRAssertionObservation.original_if_reset_clear first k
      (initial_dut first Init (Machine k) true)). by rewrite Cold.
 - apply(TValCSRAssertionObservation.TValCSRAssertionObservation.original_if_reset_clear first k
      (initial_dut first Init (Tval k) true)). by rewrite Cold.
Qed.

Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq(VarOrder.T*seq bits)).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let bound:=Nat.pred(LoFormalCircuit.LoFormalCircuit.input_count samples).
Variable tag:saved.
Variable overwrite:Store.t->Store.t->Prop.
Definition held (p:point choices) :=
 let v:=actual choices p in
 paired tag (lane_store v) (LoCircuit.LoCircuit.next_registers(view_state v)).

(* The carrying branch must reach back to a checker inside the suffix.
   Therefore the first row of a suffix after startup has to overwrite.
   The instruction-specific overwrite policy is supplied by each instance. *)
Definition row (cut:nat) (ex before after:point choices) :=
 let d:=wires ex in let r:=wires after in
 let valid:=is_zero(Store.acc 9772%num r)=false in
 (Nat.le cut (cycle choices before) /\ (valid -> quiet_row d r)) \/
 (valid /\ overwrite d r).
Definition suffix initial cut :=
 forall ex before after records,
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole ex records ->
 terminal_edge choices samples initial ex before -> terminal_edge choices samples initial before after ->
 0<cycle choices ex -> Nat.le cut (cycle choices after) -> Nat.le (cycle choices after) bound ->
 row cut ex before after.
Definition scope :=
 forall initial,terminal_init choices samples initial ->
 exists cut,Nat.le cut bound /\ suffix initial cut.

(* The step and observation rules are internal interface lemmas. The
   generated assertion consumers instantiate both with circuit proofs. *)
Definition advances :=
 forall initial cut,terminal_init choices samples initial ->
 forall ex before after records,
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole ex records ->
 terminal_edge choices samples initial ex before -> terminal_edge choices samples initial before after ->
 0<cycle choices ex ->
 (Nat.le cut (cycle choices before) -> held before) ->
 row cut ex before after -> held after.
Definition reads :=
 forall p:point choices,held p -> is_zero(Store.acc 8902%num(wires p))=true ->
 original tag choices (LoFormalExpr.LoFormalExpr.Cycle(cycle choices p))(states choices p).
Hypothesis Supported:supported_run choices samples.
Hypothesis Advance:advances.
Hypothesis Read:reads.

Section History.
Context (initial:LoCircuit.LoCircuit.circuit_state) (cut:nat).
Hypothesis Init:terminal_init choices samples initial.
Hypothesis Scope:suffix initial cut.
Local Notation run := (LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole).
Local Notation step := (terminal_edge choices samples initial).
Lemma successors current records :
 run current records -> forall after,step current after ->
 Nat.le cut (cycle choices after) -> Nat.le (cycle choices after) bound -> held after.
Proof.
 move=>Run. induction Run as [rst input s0 first Initialize Eval Prefix Trace|ex before rs Past IH L0 E0].
 - move=>after [Link E] _ _.
   have Start:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.first
     choices initial whole rst input s0 first Initialize Eval Prefix Trace.
   have Future:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Start Link E.
   have [_ Startup]:=Supported initial Init.
   have Hot:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_cycle0_hot
     choices initial whole _ _ Startup Start Logic.eq_refl.
   have Clear:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
     choices initial whole after _ Startup Future ltac:(destruct Link;reflexivity).
   have [second [StoreW State]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ Link.
   unfold held. cbv zeta. rewrite -StoreW -State. rewrite -StoreW in Clear.
   exact(second_saved first second Initialize Hot Clear tag).
 - move=>after [L1 E1] At Last.
   have Cases:0<cycle choices ex \/ cycle choices ex=0 by case:(cycle choices ex);auto.
   destruct Cases as [Live|Zero].
   + apply(Advance initial cut Init ex before after rs Past (conj L0 E0)(conj L1 E1) Live).
     * move=>Earlier. apply(IH before (conj L0 E0) Earlier).
       rewrite (EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle _ _ _ _ _ _ L1) in Last.
       exact(Nat.le_trans _ _ _ (Nat.le_succ_diag_r _) Last).
     * exact(Scope ex before after rs Past (conj L0 E0)(conj L1 E1) Live At Last).
   + have [_ Startup]:=Supported initial Init.
     have WB:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Past L0 E0.
     have Check:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ WB L1 E1.
     have Clear1:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
       choices initial whole before _ Startup WB ltac:(destruct L0;reflexivity).
     have Clear2:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
       choices initial whole after _ Startup Check ltac:(destruct L1;reflexivity).
     have Hot:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_cycle0_hot
       choices initial whole ex rs Startup Past Zero.
     have [middle [M MW]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ L0.
     have [obs [O MO]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ L1.
     unfold held. cbv zeta. rewrite -O -MO. rewrite -M in Clear1. rewrite -O in Clear2.
     destruct Past as [rst input s0 first Initialize Eval Prefix Trace|previous current earlier Ifirst Link Eval].
     * exact(third_saved first middle obs Initialize Hot Clear1 Clear2 tag).
     * destruct Link. discriminate Zero.
Qed.
End History.

Lemma at_final initial current records :
 terminal_init choices samples initial -> scope ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 cycle choices current=bound ->
 original tag choices (LoFormalExpr.LoFormalExpr.Cycle(cycle choices current))(states choices current).
Proof.
 move=>Init Domain History Final.
 have [_ Startup]:=Supported initial Init.
 destruct History as [rst input s0 first Initialize Eval Prefix Trace|ex before rs Past L0 E0].
 - have Start:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.first
     choices initial whole rst input s0 first Initialize Eval Prefix Trace.
   have Hot:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_cycle0_hot
       _ _ _ _ _ Startup Start Logic.eq_refl.
   exact(reset_tag tag first Initialize Hot).
 - have [cut [At Scope]]:=Domain initial Init.
   have Run:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Past L0 E0.
   have Positive:0<cycle choices before by destruct L0;reflexivity.
   have Clear:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_later_clear
       choices initial whole before _ Startup Run Positive.
   have Pair:=successors initial cut Init Scope ex rs Past before (conj L0 E0)
      ltac:(by rewrite Final) ltac:(rewrite Final;exact(Nat.le_refl _)).
   apply(Read before Pair). by rewrite /wires
      (ActualReferenceReset.ActualReferenceReset.reference_reset_equal (actual choices before)).
Qed.

Theorem generated result :
 generated_lo_run choices samples=Some result -> scope ->
 original tag choices (LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Domain.
 have [initial [Initialize Execute]]:=LoRunPrefixSamples.LoRunPrefixSamples.successful_run_exact_samples
   choices 0%num [::lo_module_0] lo_module_0_ports lo_module_0_stmts samples result OriginalX0Assertion.x0_top_lookup Run.
 have Init:terminal_init choices samples initial:=Initialize.
 have Count:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count samples.
 case Samples:(LoRunPrefixSamples.LoRunPrefixSamples.samples samples)=>[|sample tail] in Execute.
 - rewrite Samples in Count. cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]in Execute. injection Execute as Same.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase samples=LoFormalExpr.LoFormalExpr.Initial
     by unfold LoFormalCircuit.LoFormalCircuit.observation_phase;rewrite -Count.
   rewrite Phase -Same. exact(initial_tag tag choices _ initial Init).
 - rewrite Samples in Count. have Prefix:LoRunPrefixSamples.LoRunPrefixSamples.samples samples=(sample::tail)++[::]by rewrite Samples cats0.
   have [current [records [Execution [State Cycle]]]]:=LoadSynchronizedReceiptRunSlim.LoadSynchronizedReceiptRunSlim.execute_prefix
     choices samples initial sample tail [::] (LoCircuit.LoCircuit.final_state result) Prefix Init Execute.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase samples=LoFormalExpr.LoFormalExpr.Cycle(cycle choices current).
   { unfold LoFormalCircuit.LoFormalCircuit.observation_phase. by rewrite -Count Cycle. }
   rewrite Phase -State. apply(at_final initial current records Init Domain Execution).
   by rewrite /bound -Count Cycle.
Qed.
End Run.
End IMCExceptionPairedSuffix.
