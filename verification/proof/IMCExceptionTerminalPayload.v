From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCExceptionTerminalEvents.
Module IMCExceptionTerminalPayload.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionDUTOnly.IMCExceptionDUTOnly.
Import IMCExceptionReferenceFaultKey.IMCExceptionReferenceFaultKey.
Import IMCExceptionReferenceFaultAddress.IMCExceptionReferenceFaultAddress.
Import IMCExceptionReferenceOriginRows.IMCExceptionReferenceOriginRows.
Import IMCExceptionReferenceOriginPartition.IMCExceptionReferenceOriginPartition.
Import IMCExceptionSystemMemoryRow.IMCExceptionSystemMemoryRow.
Import IMCExceptionStatusEndpoints.IMCExceptionStatusEndpoints.
Import IMCExceptionTerminalEvents.IMCExceptionTerminalEvents.
Import IMCExceptionEventHistory.IMCExceptionEventHistory.
Local Opaque lo_module_0_stmts TE.vtyp Store.acc LoFormalCircuit.LoFormalCircuit.eval_module.

(* The payload comparison is enabled by either event. On a reference
   event the DUT already carries the current instruction and captured PC,
   even if the DUT event bit is zero. No equality of the event flags is
   required on that arm. For the PC alone the inactive reference also
   carries zero, so a current PC of zero needs no event test. *)
Definition row (pc:bool) (d r:Store.t) :=
 IMCExceptionTerminalQuiet.IMCExceptionTerminalQuiet.quiet_row d r \/
 omitted_word(Store.acc 9773%num r) \/
 (exists i,IMCExceptionReferenceFaultKey.IMCExceptionReferenceFaultKey.source_pattern i (Store.acc 9773%num r) /\ (memory i -> sum_condition i r)) \/
 (pc=true /\ Store.acc 14718%num r=zeros 64).

Lemma includes_terminal pc d r : terminal_row d r -> row pc d r.
Proof.
 move=>[Quiet|[Compressed|[i [Pattern Test]]]].
 - by left.
 - right. left. exact(proj1(terminal_split d r Compressed)).
 - right. right. left. exists i. split;first exact Pattern.
   move=>Mem. exact(proj1(Test Mem)).
Qed.

Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq(VarOrder.T*seq bits)).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let bound:=Nat.pred(LoFormalCircuit.LoFormalCircuit.input_count samples).
Definition payload_input pc :=
 forall initial,terminal_init choices samples initial ->
 forall ex before after records,
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole ex records ->
 terminal_edge choices samples initial ex before ->terminal_edge choices samples initial before after ->
 cycle choices after=bound ->
 is_zero(Store.acc 9772%num(wires after))=false -> row pc (wires ex)(wires after).

Lemma terminal_sufficient pc : terminal_input choices samples -> payload_input pc.
Proof.
 move=>Policy initial Init ex before after records Past A B Last Valid.
 exact(includes_terminal pc _ _ (Policy initial Init ex before after records Past A B Last Valid)).
Qed.

(* This concerns only the source restriction. The PC proof separately
   requires its earlier transport witness. *)
Lemma payload_pc_sufficient : payload_input false -> payload_input true.
Proof.
 move=>Policy initial Init ex before after records Past A B Last Valid.
 have Cases:=Policy initial Init ex before after records Past A B Last Valid.
 unfold row in Cases |- *. destruct Cases as[Q|[O|[R|[Impossible _]]]].
 - by left.
 - by right;left.
 - by right;right;left.
 - discriminate Impossible.
Qed.

Hypothesis Supported:supported_run choices samples.
Lemma classify pc initial ex before after records :
 payload_input pc -> terminal_init choices samples initial ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole ex records ->
 terminal_edge choices samples initial ex before ->terminal_edge choices samples initial before after ->
 cycle choices after=bound ->
 synced(wires after) \/
 (is_zero(Store.acc 9772%num(wires after))=false /\
  Store.acc 9626%num(wires after)=[::true;true] /\
  (is_zero(Store.acc 14810%num(wires after))=false \/
   (pc=true /\ Store.acc 14718%num(wires after)=zeros 64))).
Proof.
 move=>Policy Init Run [L0 E0] [L1 E1] Final.
 case Valid:(is_zero(Store.acc 9772%num(wires after))).
 - left. exact(IMCExceptionTerminalEvents.IMCExceptionTerminalEvents.invalid
    choices samples Supported initial ex before after records Init Run (conj L0 E0)(conj L1 E1) Valid).
 have [Legal Startup]:=Supported initial Init.
 have WB:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Run L0 E0.
 have Check:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ WB L1 E1.
 have Machine:=IMCExceptionStatusRun.IMCExceptionStatusRun.reference_machine choices samples initial Init Legal Startup
    after _ Check ltac:(destruct L1;reflexivity).
 destruct(Policy initial Init ex before after records Run (conj L0 E0)(conj L1 E1) Final Valid) as [Quiet|Active].
 - left. exact(IMCExceptionTerminalQuiet.IMCExceptionTerminalQuiet.quiet choices samples initial
    Init Legal Startup ex before after records Run (conj L0 E0)(conj L1 E1) Valid Quiet).
 right. split;first reflexivity. split;first exact Machine.
 destruct Active as [Omitted|[[i [Pattern Test]]|Zero]].
 - left. have Event:=proj1(IMCExceptionReferenceOriginScope.IMCExceptionReferenceOriginScope.omitted_event
    (actual choices after) Machine Valid Omitted).
   by rewrite /wires Event.
 - left. have Key:=IMCExceptionReferenceFaultKey.IMCExceptionReferenceFaultKey.active
      (actual choices after) i Machine Valid Pattern.
   have Sum:sum_condition i (wires after).
   { destruct i;try exact(Test I);[exact Machine|exact I]. }
   have Condition:=proj2(event_condition_sum (actual choices after) i) Sum.
   by rewrite /wires (owner_raises (actual choices after) i Valid Key Condition).
 - by right.
Qed.

Lemma instruction_window initial ex before after records :
 payload_input false -> terminal_init choices samples initial ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole ex records ->
 terminal_edge choices samples initial ex before ->terminal_edge choices samples initial before after ->
 cycle choices after=bound ->
 lo_assert_backend_wbu_checker_assert_91_6 choices
   (LoFormalExpr.LoFormalExpr.Cycle(cycle choices after))(states choices after).
Proof.
 move=>Last Init Run [L0 E0] [L1 E1] Final.
 have [Sync|[Valid [Machine [Event|[Bad _]]]]]:=
   classify false initial ex before after records Last Init Run (conj L0 E0)(conj L1 E1) Final.
 - apply(IMCExceptionSyncedEvents.IMCExceptionSyncedEvents.payload (actual choices after) Sync
      IMCExceptionEventCases.IMCExceptionEventCases.Instruction6).
   move=>_ _ V E.
   have [Legal Startup]:=Supported initial Init.
   have WB:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Run L0 E0.
   have Check:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ WB L1 E1.
   have Mode:=IMCExceptionStatusRun.IMCExceptionStatusRun.reference_machine choices samples initial Init Legal Startup
      after _ Check ltac:(destruct L1;reflexivity).
   exact(IMCExceptionTerminalOwner.IMCExceptionTerminalOwner.same_instruction
      choices samples initial ex before after L0 L1 V Mode E).
 - apply(IMCExceptionEventComparison.IMCExceptionEventComparison.original_from_enabled
      (actual choices after) IMCExceptionEventComparison.IMCExceptionEventComparison.Instruction).
   move=>_.
   exact(IMCExceptionTerminalOwner.IMCExceptionTerminalOwner.same_instruction
      choices samples initial ex before after L0 L1 Valid Machine Event).
 - discriminate Bad.
Qed.

Theorem generated_instruction result :
 payload_input false -> generated_lo_run choices samples=Some result ->
 lo_assert_backend_wbu_checker_assert_91_6 choices
    (LoFormalCircuit.LoFormalCircuit.observation_phase samples) (LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Last Run.
 refine(generated_from_window choices samples Supported
   (lo_assert_backend_wbu_checker_assert_91_6 choices) (fun _ _ H=>proj1(proj1 H)) _ result Run).
 move=>initial ex before after records.
 exact(instruction_window initial ex before after records Last).
Qed.
End Run.
End IMCExceptionTerminalPayload.
