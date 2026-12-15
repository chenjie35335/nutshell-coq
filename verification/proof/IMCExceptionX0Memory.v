From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXTokenHistoryValidity DUTLSUIMCLegalIdleStrictRun.
From NutProof Require IMCExceptionX0Address IMCExceptionFaultAddressPair
 IMCExceptionSystemMemoryRun IMCExceptionReferenceFaultKey.

Module IMCExceptionX0Memory.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import IMCExceptionReferenceFaultAddress.IMCExceptionReferenceFaultAddress.
Import IMCExceptionReferenceOriginRows.IMCExceptionReferenceOriginRows.
Import IMCExceptionSystemMemoryRow.IMCExceptionSystemMemoryRow.
Import IMCExceptionSystemMemoryRun.IMCExceptionSystemMemoryRun.
Import IMCExceptionWinnerPayload.IMCExceptionWinnerPayload.
Import IMCExceptionWinnerRows.IMCExceptionWinnerRows.
Import IMCExceptionX0Immediate.IMCExceptionX0Immediate.
Import IMCExceptionX0Address.IMCExceptionX0Address.
Local Opaque lo_module_0_stmts TE.vtyp Store.acc LoFormalCircuit.LoFormalCircuit.eval_module.

(* These restrictions inspect one incoming access bit and the observed
   raw instruction. Both misalignment signals and both addresses follow. *)
Definition memory_row (d r:Store.t) :=
 let word:=Store.acc 9773%num r in
 is_zero(Store.acc 41530%num d)=true /\ x0 word /\
 exists i,memory i /\
    IMCExceptionReferenceFaultKey.IMCExceptionReferenceFaultKey.source_pattern i word /\
    unaligned i (low 32 word).

(* Same two adjacent evaluations as the terminal event checker. *)
Definition memory_edge choices samples initial (a b:point choices):Prop :=
 let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples in
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole a b /\
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle (cycle choices b))
  1 [::lo_module_0] 0%num [::] (states choices a) (inputs choices b) false=Some (states choices b).

Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq(VarOrder.T*seq bits)) (initial:LoCircuit.LoCircuit.circuit_state).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let reset_sample:=head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports) whole.
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
 1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial.
Hypothesis Legal:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole.
Local Notation run := (LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole).
Local Notation step := (memory_edge choices samples initial).

Lemma origin current records :
 run current records ->
 EXFunctionHistory.EXFunctionHistory.origin_history choices (cycle choices current)
     (states choices current)(tokens choices current)(stores choices current).
Proof.
 move=>Execution.
 have Actual:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.actual_execution choices initial whole current records Execution.
 have Trace:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Actual.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ Trace.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 exact Origin.
Qed.

Theorem payload ex before after records :
 run ex records -> step ex before -> step before after ->
 Store.acc 9626%num(wires after)=[::true;true] ->
 is_zero(Store.acc 9772%num(wires after))=false ->
 is_zero(Store.acc 14872%num(wires after))=true ->
 Store.acc 14551%num(wires after)=from_nat 8 64 ->
 memory_row (wires ex) (wires after) ->
 is_zero(Store.acc 42680%num(wires ex))=false /\
 is_zero(Store.acc 43598%num(wires ex))=false /\
 is_zero(Store.acc 14810%num(wires after))=false /\
 exists store:bool,Store.acc 14917%num(wires after)=from_nat 6(if store then 6 else 4) /\
   address_fields (wires ex) (wires after) store.
Proof.
 move=>Run [L0 E0] [L1 E1] Mode Valid Machine XLEN [Access [Zero [i [Mem [Pattern Miss]]]]].
 have WB:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Run L0 E0.
 have Check:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ WB L1 E1.
 have [owner Slot]:exists owner,EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token (tokens choices after)=Some owner.
 { case Token:(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token (tokens choices after))=>[owner|];first by exists owner.
   have Tokens:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens
     _ _ _ _ _ (origin after _ Check).
   have [_ [_ On]]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity
     _ _ _ _ Tokens _ (view_root(actual choices after)).
   rewrite Token /EXWBCheckerTokenStep.EXWBCheckerTokenStep.active /= in On.
   unfold wires in Valid. by rewrite Valid in On. }
 have Key:=IMCExceptionReferenceFaultKey.IMCExceptionReferenceFaultKey.active (actual choices after) i Mode Valid Pattern.
 have [Off|Unit]:=key_unit_or_access choices samples initial Init Legal
    ex before after records i Run L0 L1 Key Mem;first by rewrite Access in Off.
 have Idle:=DUTLSUIMCLegalIdleStrictRun.DUTLSUIMCLegalIdleStrictRun.actual_idle
    choices reset_sample initial whole Init Legal ex records Run.
 have [issue [At [FU Bus]]]:=IMCExceptionFaultAddressIssue.IMCExceptionFaultAddressIssue.from_issue
    choices initial whole ex before after owner L0 L1 (origin ex records Run) Slot Idle Unit.
 have [Same Eq]:=checker_address (actual choices after) _ _ (origin after _ Check) owner issue i Slot At FU Key Mem Zero.
 have Low:=Logic.eq_trans Bus Same.
 have Sum:=triggers _ _ _ Mem Eq Miss.
 have Cond:=proj2(event_condition_sum (actual choices after) i) Sum.
 have [Selected Trap]:=memory_winner_live choices samples initial Init Legal ex before after records i
   Run L0 L1 (conj Key Cond) Mem Unit Low.
 have Event:=owner_raises (actual choices after) i Valid Key Cond.
 have [_ Code]:=observed_code (actual choices ex) (actual choices after) i Selected Mode Valid Key Cond Machine XLEN.
 have Addr:=fault_payload (actual choices after) i Valid Key Cond.
 have Canon:MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical (effective(wires after)).
 { unfold wires. rewrite Eq. exact(signed_format _ _). }
 split;first by rewrite /wires Trap.
 split.
 - destruct i;try contradiction;
   first [exact(load_trigger (actual choices ex) Selected)|exact(store_trigger (actual choices ex) Selected)].
 split;first by rewrite /wires Event.
 exists (writes i). split.
 - by destruct i;try contradiction;exact Code.
 - apply (IMCExceptionFaultAddressPair.IMCExceptionFaultAddressPair.fields_from_format
     (wires ex) (wires after) (writes i) Low); last exact Canon.
   destruct i;try contradiction;exact Addr.
Qed.
End Run.
End IMCExceptionX0Memory.
