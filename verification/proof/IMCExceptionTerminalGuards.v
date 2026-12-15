From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCExceptionInstructionRun.
From NutProof Require IMCExceptionOwnerConditions IMCExceptionTerminalPayload
 IMCExceptionReferenceBareRun IMCExceptionReferenceOriginScope IMCExceptionReferenceJump
 IMCExceptionReferenceParityRun IMCExceptionMisaHistory IMCExceptionTerminalSource.
Module IMCExceptionTerminalGuards.
Import ActualRegisterLane.ActualRegisterLane EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger IMCExceptionDUTOnly.IMCExceptionDUTOnly.
Import IMCExceptionTerminalEvents.IMCExceptionTerminalEvents IMCExceptionTerminalPayload.IMCExceptionTerminalPayload.
Import IMCExceptionReferenceFaultKey.IMCExceptionReferenceFaultKey.
Import IMCExceptionReferenceFaultAddress.IMCExceptionReferenceFaultAddress.
Import IMCExceptionReferenceOriginPartition.IMCExceptionReferenceOriginPartition.
Import IMCExceptionSystemMemoryRow.IMCExceptionSystemMemoryRow.
Import IMCExceptionStatusEndpoints.IMCExceptionStatusEndpoints.
Local Opaque lo_module_0_stmts Store.acc TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.

(* The committed raw word selects the relevant DUT alignment check.
   This branch does not test the reference handler or its effective sum. *)
Definition dut_sources (d r:Store.t) :=
 is_zero(Store.acc 41530%num d)=true /\ ordinary_alignment d r /\
 (forall op,IMCExceptionReferenceCompressedRaw.IMCExceptionReferenceCompressedRaw.legal_memory
      op (Store.acc 9773%num r) ->
   let n:=width_code (corresponding op) in low n (Store.acc 44957%num d)=zeros n).

Definition source_row (pc:bool) (d r:Store.t) :=
 dut_sources d r \/ omitted_word(Store.acc 9773%num r) \/
 (exists i,IMCExceptionReferenceFaultKey.IMCExceptionReferenceFaultKey.source_pattern i (Store.acc 9773%num r) /\ (memory i -> sum_condition i r)) \/
 (pc=true /\ Store.acc 14718%num r=zeros 64).

Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices) (samples:seq(VarOrder.T*seq bits)).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Definition source_input pc :=
 forall initial,terminal_init choices samples initial ->
 forall ex before after records,
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole ex records ->
 terminal_edge choices samples initial ex before ->terminal_edge choices samples initial before after ->
 cycle choices after=Nat.pred(LoFormalCircuit.LoFormalCircuit.input_count samples) ->
 is_zero(Store.acc 9772%num(wires after))=false -> source_row pc (wires ex)(wires after).

Lemma forget_reference_tests pc : payload_input choices samples pc -> source_input pc.
Proof.
 intros Old initial Init ex before after records Run A B Final Valid.
 destruct (Old initial Init ex before after records Run A B Final Valid)
    as [[Access [_ [_ Align]]]|Other].
 - left. exact(conj Access Align).
 - right. exact Other.
Qed.

(* At an active reference event, replay the actual decoder and jump logic.
   With the event off, the no-handler case and both system rows contradict
   the circuit equations. The remaining ordinary rows pass alignment. *)
Lemma classify_dut_sources pc initial after records d :
 supported_run choices samples -> terminal_init choices samples initial ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole after records ->
 0<cycle choices after -> is_zero(Store.acc 9772%num(wires after))=false ->
 dut_sources d (wires after) -> row pc d (wires after).
Proof.
 move=>Support Init Check Positive Valid [Access Align].
 have [Legal Startup]:=Support initial Init.
 have Mode:=IMCExceptionStatusRun.IMCExceptionStatusRun.reference_machine
    choices samples initial Init Legal Startup after records Check Positive.
 case Ref:(is_zero(Store.acc 14810%num(wires after))).
 - left. split;first exact Access. split.
   + move=>Omitted.
     have [Raised _]:=IMCExceptionReferenceOriginScope.IMCExceptionReferenceOriginScope.omitted_event
       (actual choices after) Mode Valid Omitted.
     by rewrite /wires Raised in Ref.
   + split;last exact Align. move=>i Pattern.
     have Clear:=IMCExceptionReferenceFaultKey.IMCExceptionReferenceFaultKey.clear_sum
       (actual choices after) i Mode Valid Pattern Ref.
     split;last exact Clear.
     destruct i;try exact I.
     * exfalso. apply Clear. exact Mode.
     * exfalso. apply Clear. exact I.
 - have Class:=IMCExceptionReferenceBareRun.IMCExceptionReferenceBareRun.exact_positive
      choices samples initial Init Legal Startup after records Check Positive.
   destruct (proj1 Class Ref) as [_ [[i Selected]|[Jump|Default]]].
   + have [Pattern Sum]:=IMCExceptionTerminalSource.IMCExceptionTerminalSource.raw_trigger
       (actual choices after) i Selected.
     right. right. left. exists i. split;first exact Pattern. move=>_. exact Sum.
   + have C:=IMCExceptionMisaHistory.IMCExceptionMisaHistory.c_enabled
       choices samples initial Init Legal Startup after records Check Positive.
     have Even:=IMCExceptionReferenceParityRun.IMCExceptionReferenceParityRun.current_even
       choices samples initial Init Legal Startup after records Check Positive.
     have Off:=IMCExceptionReferenceJump.IMCExceptionReferenceJump.jump_clear (actual choices after) C Even.
     by rewrite Off in Jump.
   + have [_ IM]:=IMCExceptionInstructionRun.IMCExceptionInstructionRun.valid_imc_at_point
       choices _ initial whole Init Legal after records Check.
     right. left.
     exact(proj1(IMCExceptionReferenceOriginScope.IMCExceptionReferenceOriginScope.no_handler_iff
       (actual choices after) Mode Valid (IM Valid)) Default).
Qed.

Theorem payload_from_sources pc :
 supported_run choices samples -> source_input pc -> payload_input choices samples pc.
Proof.
 intros Support Inputs initial Init ex before after records Run A B Final Valid.
 destruct (Inputs initial Init ex before after records Run A B Final Valid) as [Dut|Other].
 - have WB:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next
      _ _ _ _ _ _ Run (proj1 A) (proj2 A).
   have Check:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next
      _ _ _ _ _ _ WB (proj1 B) (proj2 B).
   have Positive:0<cycle choices after by destruct B as [Link _];destruct Link;reflexivity.
   exact(classify_dut_sources pc initial after _ (wires ex) Support Init Check Positive Valid Dut).
 - right. exact Other.
Qed.

Theorem sources_iff pc : supported_run choices samples ->
 (source_input pc <-> payload_input choices samples pc).
Proof. move=>Support. exact(conj (payload_from_sources pc Support) (forget_reference_tests pc)). Qed.

Theorem generated_instruction_from_sources result :
 generated_lo_run choices samples=Some result -> supported_run choices samples -> source_input false ->
 lo_assert_backend_wbu_checker_assert_91_6 choices
   (LoFormalCircuit.LoFormalCircuit.observation_phase samples) (LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support Last.
 exact(IMCExceptionOwnerConditions.IMCExceptionOwnerConditions.terminal_instruction
   choices samples result Run Support (payload_from_sources false Support Last)).
Qed.

Theorem generated_pc_from_sources result :
 generated_lo_run choices samples=Some result ->
 IMCExceptionOwnerConditions.IMCExceptionOwnerConditions.earlier_owner_conditions choices samples ->
 IMCExceptionPriorPC.IMCExceptionPriorPC.earlier_events choices samples ->
 source_input true ->
 lo_assert_backend_wbu_checker_assert_90_7 choices
   (LoFormalCircuit.LoFormalCircuit.observation_phase samples) (LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Owners Earlier Last.
 have Support:supported_run choices samples.
 { move=>initial Init. have [_ Facts]:=Owners. have [Legal [Startup _]]:=Facts initial Init.
   exact(conj Legal Startup). }
 exact(IMCExceptionOwnerConditions.IMCExceptionOwnerConditions.terminal_pc
   choices samples result Run Owners Earlier (payload_from_sources true Support Last)).
Qed.
End Run.
End IMCExceptionTerminalGuards.
