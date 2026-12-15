From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCExecutionCoupledState.
From NutProof Require IMCExceptionTrapFrontier IMCExceptionReferenceBankCarry.
From NutProof Require IMCExceptionTrapCoupled.
Module IMCExceptionExecutionFrame.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.
Import IMCExceptionTrapFrontier.IMCExceptionTrapFrontier.
Import IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.
Import ActualFlatEdgeView.ActualFlatEdgeView.
Import IMCExceptionReferenceBankCarry.IMCExceptionReferenceBankCarry.
(* Project away the induction's frontier and bank only while constructing
   the new physical frame. Both are required to install the next state. *)
Record coupled choices initial whole(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Type:={
 ledger:IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.ledger;
 generated:IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.history choices initial whole current ledger;
 joint:IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.joint choices initial whole current(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole current);
 cursor_plain:IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.plain_cursor(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor _ _ _ _ _ joint);
 cell_labels:forall c,List.In c(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells _ _ _ _ _ joint) ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes c=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.capture_causes ledger(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c);
 pending_labels:IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor_causes _ _ _ _ _ joint=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes ledger;
 pending_realizes:forall cause,List.In cause(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes ledger) ->exists expected,IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.pending choices initial whole current expected(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor _ _ _ _ _ joint))cause;
 suffix:IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.physical_suffix choices initial whole current(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells _ _ _ _ _ joint)(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor _ _ _ _ _ joint))(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes ledger);
 successors:IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.chain choices initial whole current(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells _ _ _ _ _ joint)(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor _ _ _ _ _ joint))(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes ledger)
}.

Definition project choices initial whole current
 (a:IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.coupled choices initial whole current)
 : coupled choices initial whole current :=
 {| ledger:=IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.cause_log _ _ _ _ a;
    generated:=IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.generated _ _ _ _ a;
    joint:=IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.core _ _ _ _ a;
    cursor_plain:=IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.plain _ _ _ _ a;
    cell_labels:=IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.labels _ _ _ _ a;
    pending_labels:=IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.pending_labels _ _ _ _ a;
    pending_realizes:=IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.pending_realizes _ _ _ _ a;
    suffix:=IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.suffix _ _ _ _ a;
    successors:=IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.successors _ _ _ _ a |}.
Definition install choices initial whole current (a:coupled choices initial whole current)
 (front:is_zero(Store.acc 1297%num(wires current))=true ->
    carries_front choices initial whole current
      (IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected _ _ _ _ _ (joint _ _ _ _ a))
      (IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.last_retired _ _ _ _ _ (joint _ _ _ _ a))
      (IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells _ _ _ _ _ (joint _ _ _ _ a))
      (next_cf_pc (IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor _ _ _ _ _ (joint _ _ _ _ a)))
      (IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes (ledger _ _ _ _ a)))
 (rf:is_zero(Store.acc 1297%num(wires current))=true ->
    state_relation (view_state (actual choices current)))
 : IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.coupled choices initial whole current :=
 {| IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.cause_log:=ledger _ _ _ _ a;
    IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.generated:=generated _ _ _ _ a;
    IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.core:=joint _ _ _ _ a;
    IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.plain:=cursor_plain _ _ _ _ a;
    IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.labels:=cell_labels _ _ _ _ a;
    IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.pending_labels:=pending_labels _ _ _ _ a;
    IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.pending_realizes:=pending_realizes _ _ _ _ a;
    IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.suffix:=suffix _ _ _ _ a;
    IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.successors:=successors _ _ _ _ a;
    IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.frontier:=front;
    IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.bank:=rf |}.
Theorem bubble choices initial whole before after expected last records :
 history choices initial whole before expected last ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle (cycle choices after))
   1 [::lo_module_0] 0%num [::] (states choices before) (inputs choices after) false=Some (states choices after) ->
 retire_owner choices before=None ->
 history choices initial whole after (advance choices before after expected last).1 (advance choices before after expected last).2.
Proof.
 move=> History Past Link Eval Branch.
 have New:=more choices initial whole before after expected last records History Past Link Eval.
 by rewrite (reset_or_bubble choices before after expected last (or_intror Branch)) in New.
Qed.
Theorem regular choices initial whole before after expected last records :
 history choices initial whole before expected last ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle (cycle choices after))
   1 [::lo_module_0] 0%num [::] (states choices before) (inputs choices after) false=Some (states choices after) ->
 wb_event before=false ->
 history choices initial whole after (advance choices before after expected last).1 (advance choices before after expected last).2.
Proof.
 move=> History Past Link Eval Branch.
 have New:=more choices initial whole before after expected last records History Past Link Eval.
 by rewrite (ordinary_step choices before after expected last Branch) in New.
Qed.
End IMCExceptionExecutionFrame.
