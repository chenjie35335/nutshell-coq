From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCExecutionCoupledState.
From NutProof Require IMCExceptionTrapFrontier IMCExceptionReferenceBankCarry.
Module IMCExceptionTrapCoupled.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.
Import IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.
Import IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.
Import IMCExceptionTrapFrontier.IMCExceptionTrapFrontier.
Import IMCExceptionReferenceBankCarry.IMCExceptionReferenceBankCarry.
Import ActualFlatEdgeView.ActualFlatEdgeView.

(* Keep provenance indexed by the new hardware point. No past capture
   metadata is cleared on a redirect. Cancel clears pending labels. *)
Definition origin choices initial whole current :=
 IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole current.

Record coupled choices initial whole (current:point choices) : Type := {
 cause_log:IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.ledger;
 generated:IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.history choices initial whole current cause_log;
 core:joint choices initial whole current (origin choices initial whole current);
 plain:IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.plain_cursor (cursor _ _ _ _ _ core);
 labels:forall c,List.In c (cells _ _ _ _ _ core) ->
   cell_causes c=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.capture_causes cause_log (capture_id c);
 pending_labels:cursor_causes _ _ _ _ _ core=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes cause_log;
 pending_realizes:forall cause,List.In cause (IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes cause_log) ->
   exists target,IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.pending choices initial whole current target
     (next_cf_pc (cursor _ _ _ _ _ core)) cause;
 suffix:IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.physical_suffix choices initial whole current
    (cells _ _ _ _ _ core) (next_cf_pc (cursor _ _ _ _ _ core)) (IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes cause_log);
 successors:IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.chain choices initial whole current
    (cells _ _ _ _ _ core) (next_cf_pc (cursor _ _ _ _ _ core)) (IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes cause_log);
 frontier:is_zero (Store.acc 1297%num (wires current))=true ->
    carries_front choices initial whole current (expected _ _ _ _ _ core) (last_retired _ _ _ _ _ core)
    (cells _ _ _ _ _ core) (next_cf_pc (cursor _ _ _ _ _ core)) (IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes cause_log);
 bank:is_zero (Store.acc 1297%num (wires current))=true ->
    state_relation (view_state (actual choices current))
}.

Theorem install choices initial whole before after records owner raw
 (old:coupled choices initial whole before)
 (next:joint choices initial whole after (origin choices initial whole after)) :
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle (cycle choices after))
   1 [::lo_module_0] 0%num [::] (states choices before) (inputs choices after) false=Some (states choices after) ->
 wb_event before=true -> retire_owner choices before=Some owner ->
 actual_receipt choices before owner=Some raw -> Store.acc 46584%num (wires before)=[::true] ->
 cells _ _ _ _ _ next=[::] -> cursor_causes _ _ _ _ _ next=[::] ->
 cursor _ _ _ _ _ next=AwaitInput (low 39 (Store.acc 46586%num (wires before))) ->
 expected _ _ _ _ _ next=low 39 (Store.acc 46586%num (wires before)) ->
 last_retired _ _ _ _ _ next=Some (trap_receipt raw) ->
 state_relation (view_state (actual choices after)) ->
 exists state:coupled choices initial whole after,
   core _ _ _ _ state=next /\
   IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.capture_causes (cause_log _ _ _ _ state)=
   IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.capture_causes (cause_log _ _ _ _ old).
Proof.
 move=>Run Link Eval Event Retire Receipt Redirect Cells Empty Cursor Expected Last Bank.
 pose old_log:=cause_log _ _ _ _ old.
 pose advanced:=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.advance
    (cycle choices before) (point_store choices before) old_log.
 have Cancel:IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel (point_store choices before)=true.
 { change (Store.acc 46584%num (point_store choices before)=[::true]) in Redirect.
   rewrite /IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel Redirect. by case:(is_zero _). }
 have NoPending:IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes advanced=[::]
   :=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.canceled_pending _ _ _ Cancel.
 have OldLabels:IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.capture_causes advanced=
    IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.capture_causes old_log
   by rewrite /advanced /IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.advance Cancel.
 have Hist:=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.next choices initial whole before after
    old_log records (generated _ _ _ _ old) Run Link Eval.
 unshelve refine(ex_intro _ {| cause_log:=advanced; generated:=Hist; core:=next; bank:=fun _=>Bank |}
    (conj Logic.eq_refl OldLabels)).
 - rewrite Cursor. exact I.
 - move=>c Member. rewrite Cells in Member. exact(False_rect _ Member).
 - by rewrite Empty NoPending.
 - move=>cause Member. rewrite NoPending in Member. exact(False_rect _ Member).
 - rewrite Cells. exact I.
 - rewrite Cells. exact I.
 - move=>_. rewrite Expected Last Cells Cursor. cbn [next_cf_pc]. rewrite (low_low _ (leqnn 39)).
   right. exact(projected_birth choices initial whole before after records owner raw
     Run Link Eval Event Retire Receipt Redirect).
Qed.
Print Assumptions install.
End IMCExceptionTrapCoupled.
