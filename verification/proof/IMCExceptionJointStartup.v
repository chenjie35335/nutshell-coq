From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IMCPCNormalFrontierResetRelease IMCPCNormalFrontierInitialization.
From NutProof Require IMCExceptionTrapCoupled.
Module IMCExceptionJointStartup.
(* The canonical initial state and release state have no retired
   instructions. Copy their concrete pipeline and frontend fields, using
   the real reset-cycle replay of the exception-aware cursor. *)
Definition copy choices initial whole current
 (source:IMCPCJointSchema.IMCPCJointSchema.joint choices initial whole current (IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole current))
 (actual:IMCExceptionCursorLedger.IMCExceptionCursorLedger.history choices initial whole current (IMCPCJointSchema.IMCPCJointSchema.expected _ _ _ _ _ source)
    (IMCPCJointSchema.IMCPCJointSchema.last_retired _ _ _ _ _ source)) :
 IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.joint choices initial whole current (IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.origin choices initial whole current) :=
 {| IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected:=IMCPCJointSchema.IMCPCJointSchema.expected _ _ _ _ _ source;
    IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.last_retired:=IMCPCJointSchema.IMCPCJointSchema.last_retired _ _ _ _ _ source;
    IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.actual_effect_replay:=actual;
    IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected_reference:=IMCPCJointSchema.IMCPCJointSchema.expected_reference _ _ _ _ _ source;
    IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cache:=IMCPCJointSchema.IMCPCJointSchema.cache _ _ _ _ _ source;
    IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.relay:=IMCPCJointSchema.IMCPCJointSchema.relay _ _ _ _ _ source;
    IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.physical_q:=IMCPCJointSchema.IMCPCJointSchema.physical_q _ _ _ _ _ source;
    IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.physical_seed:=IMCPCJointSchema.IMCPCJointSchema.physical_seed _ _ _ _ _ source;
    IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.pending:=IMCPCJointSchema.IMCPCJointSchema.pending _ _ _ _ _ source;
    IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.physical_history:=IMCPCJointSchema.IMCPCJointSchema.physical_history _ _ _ _ _ source;
    IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.owners:=IMCPCJointSchema.IMCPCJointSchema.owners _ _ _ _ _ source;
    IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.front_entry:=IMCPCJointSchema.IMCPCJointSchema.front_entry _ _ _ _ _ source;
    IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.front_last:=IMCPCJointSchema.IMCPCJointSchema.front_last _ _ _ _ _ source;
    IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.front_origins:=IMCPCJointSchema.IMCPCJointSchema.front_origins _ _ _ _ _ source;
    IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.front_items:=IMCPCJointSchema.IMCPCJointSchema.front_items _ _ _ _ _ source;
    IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.front_sources:=IMCPCJointSchema.IMCPCJointSchema.front_sources _ _ _ _ _ source;
    IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.frontend_history:=IMCPCJointSchema.IMCPCJointSchema.frontend_history _ _ _ _ _ source;
    IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells:=IMCPCJointSchema.IMCPCJointSchema.cells _ _ _ _ _ source;
    IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor:=IMCPCJointSchema.IMCPCJointSchema.cursor _ _ _ _ _ source;
    IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.live_complete:=IMCPCJointSchema.IMCPCJointSchema.live_complete _ _ _ _ _ source;
    IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.live_sources:=IMCPCJointSchema.IMCPCJointSchema.live_sources _ _ _ _ _ source;
    IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.live_order:=IMCPCJointSchema.IMCPCJointSchema.live_order _ _ _ _ _ source;
    IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.writeback_source:=IMCPCJointSchema.IMCPCJointSchema.writeback_source _ _ _ _ _ source;
    IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.execute_source:=IMCPCJointSchema.IMCPCJointSchema.execute_source _ _ _ _ _ source;
    IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor_source:=IMCPCJointSchema.IMCPCJointSchema.cursor_source _ _ _ _ _ source;
    IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cell_causes_actual:=IMCPCJointSchema.IMCPCJointSchema.cell_causes_actual _ _ _ _ _ source;
    IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor_causes:=IMCPCJointSchema.IMCPCJointSchema.cursor_causes _ _ _ _ _ source;
    IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor_causes_actual:=IMCPCJointSchema.IMCPCJointSchema.cursor_causes_actual _ _ _ _ _ source;
    IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.captured_pc_chain:=IMCPCJointSchema.IMCPCJointSchema.captured_pc_chain _ _ _ _ _ source |}.

Theorem release choices reset_sample initial whole input states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle 0) initial input states)
 (Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial)
 (First:LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle 0) 1 [::lo_module_0] 0%num [::] initial input false=Some states)
 (Run:LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole (IMCPCNormalFrontierInitialization.IMCPCNormalFrontierInitialization.first_point choices view) [::])
 (after:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices) :
 let before:=IMCPCNormalFrontierInitialization.IMCPCNormalFrontierInitialization.first_point choices view in
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after)) 1 [::lo_module_0] 0%num [::]
   (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before) (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after) false=Some (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 is_zero (Store.acc 1297%num (IMCExceptionCursorLedger.IMCExceptionCursorLedger.wires before))=false ->
 (is_zero (Store.acc 1297%num (IMCExceptionCursorLedger.IMCExceptionCursorLedger.wires after))=true ->
    RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation (ActualFlatEdgeView.ActualFlatEdgeView.view_state (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))) ->
 exists next:IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.coupled choices initial whole after,
 IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.last_retired _ _ _ _ _ (IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.core _ _ _ _ next)=None.
Proof.
 move=>before Domain Link Eval Hot Bank.
 pose state:=IMCPCNormalFrontierInitialization.IMCPCNormalFrontierInitialization.state choices reset_sample initial whole input states view Init First Run.
 pose base:=IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ state.
 have Seed:IMCExceptionCursorLedger.IMCExceptionCursorLedger.history choices initial whole before (IMCPCJointSchema.IMCPCJointSchema.expected _ _ _ _ _ base) (IMCPCJointSchema.IMCPCJointSchema.last_retired _ _ _ _ _ base).
 { exact(IMCExceptionCursorLedger.IMCExceptionCursorLedger.seed choices initial whole before [::] Run Logic.eq_refl). }
 have [result [Cells [Cursor [Causes [Expected Last]]]]]:=
    IMCPCNormalFrontierResetRelease.IMCPCNormalFrontierResetRelease.empty_joint choices reset_sample initial whole before after [::] base Init Domain Run Link Eval Hot.
 have NoneBefore:=IMCPCNormalFrontierResetRelease.IMCPCNormalFrontierResetRelease.before_retire_none choices before Hot.
 have EmptyLast:IMCPCJointSchema.IMCPCJointSchema.last_retired _ _ _ _ _ result=None.
 { rewrite Last /IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance NoneBefore.
   case:(is_zero (Store.acc 1297%num (ActualRegisterLane.ActualRegisterLane.lane_store (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))); reflexivity. }
 have Actual:IMCExceptionCursorLedger.IMCExceptionCursorLedger.history choices initial whole after (IMCPCJointSchema.IMCPCJointSchema.expected _ _ _ _ _ result) (IMCPCJointSchema.IMCPCJointSchema.last_retired _ _ _ _ _ result).
 { have Next:=IMCExceptionCursorLedger.IMCExceptionCursorLedger.more choices initial whole before after _ _ [::] Seed Run Link Eval.
   rewrite (IMCExceptionCursorLedger.IMCExceptionCursorLedger.reset_or_bubble choices before after _ _ (or_intror NoneBefore)) in Next.
   by rewrite Expected Last. }
 have Cancel:IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel (ActualRegisterLane.ActualRegisterLane.lane_store (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=true.
 { rewrite /IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel (FetchResetAliases.FetchResetAliases.cache_reset_equal (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)) Hot. reflexivity. }
 pose advanced:=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.advance (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before) (ActualRegisterLane.ActualRegisterLane.lane_store (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)) (IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.ledger _ _ _ _ state).
 have Empty:IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes advanced=[::] by rewrite /advanced /IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.advance Cancel.
 have History:=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.next choices initial whole before after (IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.ledger _ _ _ _ state) [::]
   (IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.generated _ _ _ _ state) Run Link Eval.
 unshelve refine (ex_intro _
  {| IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.cause_log:=advanced; IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.generated:=History; IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.core:=copy choices initial whole after result Actual;
     IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.bank:=Bank |} EmptyLast).
 - change (IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.plain_cursor (IMCPCJointSchema.IMCPCJointSchema.cursor _ _ _ _ _ result)). rewrite Cursor. exact I.
 - move=>c Member. change (List.In c (IMCPCJointSchema.IMCPCJointSchema.cells _ _ _ _ _ result)) in Member.
   rewrite Cells in Member. exact(False_rect _ Member).
 - change (IMCPCJointSchema.IMCPCJointSchema.cursor_causes _ _ _ _ _ result=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes advanced). by rewrite Causes Empty.
 - move=>cause Member. rewrite Empty in Member. exact(False_rect _ Member).
 - cbn [copy IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor]. rewrite Cells. exact I.
 - cbn [copy IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor]. rewrite Cells. exact I.
 - move=>_. left. cbn [copy IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.last_retired].
   rewrite /IMCExceptionTrapFrontier.IMCExceptionTrapFrontier.ordinary_front EmptyLast /IMCPCNormalSuccessorFrontier.IMCPCNormalSuccessorFrontier.entry Cells Cursor /= Expected
     (IMCPCNormalFrontierResetRelease.IMCPCNormalFrontierResetRelease.expected_vector choices initial whole before after base Hot).
   by rewrite (low_low _ (leqnn 39)).
Qed.
End IMCExceptionJointStartup.
