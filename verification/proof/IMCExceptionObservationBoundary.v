From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCExceptionTerminalSource IMCExceptionFailureSites IMCExceptionSystemCompressedRun.
Module IMCExceptionObservationBoundary.
Import IMCExceptionTerminalSource.IMCExceptionTerminalSource.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionJointIteration.IMCExceptionJointIteration.
Import IMCExceptionObservedRun.IMCExceptionObservedRun.
Import IMCExceptionSavedEndpoints.IMCExceptionSavedEndpoints.
Import IMCExceptionOverallRun.IMCExceptionOverallRun.
Import IMCExceptionOwnerDecision.IMCExceptionOwnerDecision.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import IMCExceptionReferenceOriginPartition.IMCExceptionReferenceOriginPartition.
Import IMCExceptionReferenceOriginWinning.IMCExceptionReferenceOriginWinning.
Import IMCExceptionReferenceFaultKey.IMCExceptionReferenceFaultKey.
Import IMCExceptionReferenceFaultAddress.IMCExceptionReferenceFaultAddress.
Import IMCExceptionSystemCompressedBase.IMCExceptionSystemCompressedBase.
Import IMCExceptionSystemWinners.IMCExceptionSystemWinners.
Import IMCExceptionSystemVector.IMCExceptionSystemVector.
Import IMCExceptionAccessSite.IMCExceptionAccessSite.
Local Notation mem := IMCExceptionSystemMemoryRow.IMCExceptionSystemMemoryRow.memory.
Local Notation cmem := IMCExceptionReferenceCompressedRaw.IMCExceptionReferenceCompressedRaw.legal_memory.
Local Opaque lo_module_0_stmts TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module Store.acc.

(* The four restrictions concern the current committed instruction,
   the captured fetch input, and address arithmetic. None compares
   architectural states or the two processors' event outputs. *)
Definition aligned_compressed_base (r:Store.t) :=
 forall op,cmem op (Store.acc 9773%num r) ->
 low (count op) (Store.acc (bank op r) r)=zeros (count op).
Definition access_covered (d r:Store.t) :=
 is_zero(Store.acc 41530%num d)=false -> exists i,ordinary_trigger r i.
Definition break_input (d:Store.t) :=
 is_zero(Store.acc 43311%num d)=false \/ is_zero(Store.acc 41528%num d)=false.
Definition priority_input (d r:Store.t) :=
 is_zero(Store.acc 41530%num d)=false ->
 forall i,ordinary_trigger r i -> i=EBREAK /\ break_input d.
Definition tval_format (r:Store.t) :=
 forall i,mem i -> ordinary_trigger r i ->
 let a:=effective r in NBitsDef.high 25 a=(if is_zero(extract 38 38 a)then zeros 25 else ones 25).

Definition observed_to (bound:nat) choices samples (condition:Store.t->Store.t->Prop) :=
 let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples in
 forall initial,initialized choices samples initial ->
 forall ex before after records,
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole ex records ->
 edge choices samples initial ex before -> edge choices samples initial before after ->
 Nat.le (cycle choices after) bound ->
 is_zero(Store.acc 9772%num(wires after))=false -> condition (wires ex) (wires after).
Definition observed choices samples :=
 observed_to (Nat.pred(LoFormalCircuit.LoFormalCircuit.input_count samples)) choices samples.
Definition event_inputs_to bound choices samples :=
 observed_to bound choices samples (fun d r=>supported_halfword r /\ aligned_compressed_base r /\ access_covered d r).
Definition event_inputs choices samples :=
 event_inputs_to (Nat.pred(LoFormalCircuit.LoFormalCircuit.input_count samples)) choices samples.
Definition priority_inputs choices samples := observed choices samples priority_input.
Definition format_inputs choices samples := observed choices samples (fun _ r=>tval_format r).



Lemma first_break {choices p prev inputs states} (view:edge_view choices p prev inputs states) :
 break_input(lane_store view) -> dut_selected view 13.
Proof.
 move=>On. split.
 - change(is_zero(Store.acc 43250%num(lane_store view))=false).
   rewrite (guard3 view) /high. destruct On as [Internal|Payload].
   + by rewrite Internal.
   + by rewrite Payload orbT.
 - move=>k L H. move/ltP:L=>L. move/ltP:H=>H. lia.
Qed.

Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices) (samples:seq(VarOrder.T*seq bits)).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Hypothesis Law:conditions choices samples.

Theorem event_complete_route bound : event_scope choices samples -> event_inputs_to bound choices samples -> unresolved_to choices samples bound -> False.
Proof.
 move=>Route Limits [start [ex [before [after [records [Init [Run [A [B [Prior [Gap [Valid [Problem Bound]]]]]]]]]]]]].
 have [Handler [Aligned Cover]]:=Limits start Init ex before after records Run A B Bound Valid.
 destruct Problem as [[Trap [Quiet _]]|[_ [Missing _]]];last exact(Handler Missing).
 have [Legal Startup]:=Route start Init.
 destruct Gap as [[_ [Off _]]|[WB _]];first by rewrite Trap in Off.
 have [[Access _]|[op [Memory [_ [_ [_ Mis]]]]]]:=
   IMCExceptionSystemCompressedRun.IMCExceptionSystemCompressedRun.cases
     choices samples start Init Legal Startup ex before after records Run A B Prior WB Valid Quiet.
 - have [i [Pattern Trigger]]:=Cover Access.
   have Past:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Run (proj1 A)(proj2 A).
   have Future:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Past (proj1 B)(proj2 B).
   have Positive:0<cycle choices after by destruct B as [Link _];destruct Link;reflexivity.
   have Mode:=IMCExceptionStatusRun.IMCExceptionStatusRun.reference_machine choices samples start Init Legal Startup
     after _ Future Positive.
   exact(clear_sum (actual choices after) i Mode Valid Pattern Quiet Trigger).
 - exact(Mis (Aligned op Memory)).
Qed.

Theorem event_complete_to bound : event_inputs_to bound choices samples -> unresolved_to choices samples bound -> False.
Proof. exact(event_complete_route bound (scope_of_conditions choices samples Law)). Qed.

Theorem event_complete : event_inputs choices samples -> unresolved choices samples -> False.
Proof. exact(event_complete_to (Nat.pred(LoFormalCircuit.LoFormalCircuit.input_count samples))). Qed.

(* The priority restriction applies only to a faulting ordinary row
   with the captured access bit set. BreakAccess.priority_exact separately
   recovers the actual source masking that precludes this combination. *)
Theorem saved_complete :
 priority_inputs choices samples -> format_inputs choices samples ->
 unresolved_fields choices samples -> False.
Proof.
 move=>Priority Format [start [ex [before [after [records [i [Init [Run [A [B [_ [_ [_ [Row [Problem Bound]]]]]]]]]]]]]]].
 have [Valid _]:=IMCExceptionReferenceWord.IMCExceptionReferenceWord.selected_raw (actual choices after) i (proj1 Row).
 have Trigger:=raw_trigger (actual choices after) i Row.
 destruct Problem as [[[Access _] Different]|[Memory Wrong]].
 - have [Same On]:=Priority start Init ex before after records Run A B Bound Valid Access i Trigger.
   subst i. exact(Different (first_break (actual choices ex) On)).
 - apply Wrong. split;first by rewrite /effective size_low.
   exact(Format start Init ex before after records Run A B Bound Valid i Memory Trigger).
Qed.
End Run.
End IMCExceptionObservationBoundary.
