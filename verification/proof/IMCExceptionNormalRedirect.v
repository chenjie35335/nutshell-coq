From NutProof Require IMCExceptionRouting.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane EXMemoryReportExecutionAncestor EXWBCheckerTokenStep FetchRedirectPipelineCancellation IMCFetchActivePendingStep IMCNoExceptionExecutionDomain IMCPCActualCausalRoutes IMCPCActualSuccessorLedger IMCPCConcreteCausalLedger IMCPCExecutionCoupledState IMCPCExpectedCursorLedger IMCPCGeneratedCausalLedger IMCPCHeadActualOwnerPC IMCPCJointInvariantDraft IMCPCJointSchema IMCPCReceiptCausalProvenance IMCPCReceiptLedgerLift IMCPCSchemaHeadView IMCRedirectCursorStep IMCRedirectActualReceipt IMCRedirectEvenReceipt IMCRedirectLiveStep IMCRedirectReceiptSuccessor LoRunPrefixSamples LoadSynchronizedReceiptExecution MemoryQueueControlEdge RFPhaseCorrespondence.

From NutProof Require IMCExceptionExecutionFrame IMCExceptionRedirectReceiptSuccessor IMCExceptionObservedHead IMCExceptionOrdinaryEven IMCExceptionNormalNoRedirect.
Module IMCExceptionNormalRedirect.
Theorem actual_joint_with_even_receipt choices inputs initial before after records provenance
 (joint:IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.joint choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before provenance):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->
 is_zero(Store.acc 46594%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::true] ->
 low 39(Store.acc 7919%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=low 39(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected _ _ _ _ _ joint) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)) ->
 (forall owner receipt,IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=Some owner ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt ->lsb(low 39(Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))=false ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt=low 39(Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))) ->
 exists next:IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.joint choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after),
 IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells _ _ _ _ _ next=[::] /\IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor_causes _ _ _ _ _ next=[::] /\IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.plain_cursor(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor _ _ _ _ _ next) /\
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor _ _ _ _ _ next)=low 39(Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) /\
 (IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected _ _ _ _ _ next,IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.last_retired _ _ _ _ _ next)=IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance choices before after(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected _ _ _ _ _ joint)(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.last_retired _ _ _ _ _ joint).
Proof.
 move=>Init Domain Past Link Eval Clear AfterClear FetchClear Redirect OwnerPC Bank EvenReceipt.
 have[owner[receipt[Retire[Receipt[Advance[Target Match]]]]]]:=IMCExceptionRedirectReceiptSuccessor.IMCExceptionRedirectReceiptSuccessor.actual_reference_successor choices inputs initial before after records(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected _ _ _ _ _ joint)(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.last_retired _ _ _ _ _ joint)Init Domain Past Link Eval Clear AfterClear Redirect(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected_reference _ _ _ _ _ joint)OwnerPC Bank.
 have Replay:=IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.regular choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected _ _ _ _ _ joint)(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.last_retired _ _ _ _ _ joint)records(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.actual_effect_replay _ _ _ _ _ joint)Past Link Eval (proj1 (proj2 Domain)).
 rewrite Advance in Replay.
 have IM:=proj1 Domain.
 have[cache1[relay1[q1[PhysicalHistory[Queued[FetchPC Cursor]]]]]]:=IMCRedirectCursorStep.IMCRedirectCursorStep.actual_step choices _ initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cache _ _ _ _ _ joint)(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.relay _ _ _ _ _ joint)(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.physical_q _ _ _ _ _ joint)(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.physical_seed _ _ _ _ _ joint)(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.pending _ _ _ _ _ joint)Init IM Past(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.physical_history _ _ _ _ _ joint)Link FetchClear Redirect.
 have[origins1[sources1[owners1[Frontend LiveEmpty]]]]:=IMCRedirectLiveStep.IMCRedirectLiveStep.actual_step choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.front_entry _ _ _ _ _ joint)(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.front_last _ _ _ _ _ joint)(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.front_origins _ _ _ _ _ joint)(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.front_items _ _ _ _ _ joint)(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.front_sources _ _ _ _ _ joint)(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.owners _ _ _ _ _ joint)(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.frontend_history _ _ _ _ _ joint)Link Eval Redirect.
 have Tokens:EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)=None /\EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)=None.
 { destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache0 query output v0 v1 Actual Prefix Known].
   exact(FetchRedirectPipelineCancellation.FetchRedirectPipelineCancellation.next_slots_empty v0 k tok Redirect). }
 unshelve refine(ex_intro _ {|IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected:=IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt;IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.last_retired:=Some receipt;
 IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.actual_effect_replay:=Replay;IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected_reference:=Match;
 IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cache:=cache1;IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.relay:=relay1;IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.physical_q:=q1;IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.physical_seed:=IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.physical_seed _ _ _ _ _ joint;IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.pending:=None;IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.physical_history:=PhysicalHistory;
 IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.owners:=owners1;IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.front_entry:=None;IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.front_last:=IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.front_last _ _ _ _ _ joint;IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.front_origins:=origins1;IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.front_items:=[::];IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.front_sources:=sources1;IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.frontend_history:=Frontend;
 IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells:=[::];IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor:=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.AwaitInput(low 39(Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))));IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor_causes:=[::]|} (conj Logic.eq_refl(conj Logic.eq_refl(conj I(conj (low_low (Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) (leqnn 39)) (Logic.eq_sym Advance)))))).
 - exact(Logic.eq_sym LiveEmpty).
 - by move=>c Member;inversion Member.
 - constructor.
 - by move=>other Slot;rewrite(proj2 Tokens)in Slot.
 - by move=>other Slot;rewrite(proj1 Tokens)in Slot.
 - exact Cursor.
 - by move=>c Member;inversion Member.
 - by move=>cause Member;inversion Member.
 - move=>Ignored.
   case Odd:(lsb(low 39(Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))).
   + right;right.
     change(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.blocked choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt)(low 39(low 39(Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))))).
     exact(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.actual_odd choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt)
       (low 39(low 39(Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))))
       (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))cache1 relay1 q1(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.physical_seed _ _ _ _ _ joint)None
       (low 39(Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))) Init IM PhysicalHistory Cursor Odd (low_low (low 39(Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))) (leqnn 39))).
   + left.
     rewrite(EvenReceipt owner receipt Retire Receipt Odd). by rewrite !(low_low _(leqnn 39)).
Qed.

Theorem assemble_witness choices initial whole before after records
 (state:IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.coupled choices initial whole before)
 (next:IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.joint choices initial whole after(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole after)):
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=true ->
 IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells _ _ _ _ _ next=[::] ->IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor_causes _ _ _ _ _ next=[::] ->IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.plain_cursor(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor _ _ _ _ _ next) ->
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor _ _ _ _ _ next)=low 39(Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 (IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected _ _ _ _ _ next,IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.last_retired _ _ _ _ _ next)=IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance choices before after(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected _ _ _ _ _(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ state))(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.last_retired _ _ _ _ _(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ state)) ->
 exists result:IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.coupled choices initial whole after,
 IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells _ _ _ _ _(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ result)=[::] /\
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor _ _ _ _ _(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ result))=low 39(Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) /\
 (IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected _ _ _ _ _(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ result),IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.last_retired _ _ _ _ _(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ result))=IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance choices before after(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected _ _ _ _ _(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ state))(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.last_retired _ _ _ _ _(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ state)) /\
 IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.ledger _ _ _ _ result=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.advance(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.ledger _ _ _ _ state).

Proof.
 move=>Past Link Eval Canceled Cells Pending Plain NextPC Advance.
 unshelve refine(ex_intro _ {|IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.ledger:=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.advance(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.ledger _ _ _ _ state);
 IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.generated:=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.next choices initial whole before after(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.ledger _ _ _ _ state)records(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.generated _ _ _ _ state)Past Link Eval;
 IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint:=next;IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.cursor_plain:=Plain|} _).
 - move=>c Member. change(List.In c(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells _ _ _ _ _ next))in Member. rewrite Cells in Member. exact(False_rect _ Member).
 - change(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor_causes _ _ _ _ _ next=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.advance(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.ledger _ _ _ _ state))).
   rewrite Pending(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.canceled_pending _ _ _ Canceled). reflexivity.
 - move=>cause Member. rewrite(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.canceled_pending _ _ _ Canceled)in Member. exact(False_rect _ Member).
 - change(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.physical_suffix choices initial whole after(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells _ _ _ _ _ next)(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor _ _ _ _ _ next))(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.advance(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.ledger _ _ _ _ state)))).
   rewrite/IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.physical_suffix Cells. exact I.
 - change(IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.chain choices initial whole after(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells _ _ _ _ _ next)(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cursor _ _ _ _ _ next))(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.advance(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.ledger _ _ _ _ state)))).
   rewrite Cells. exact I.
 - exact(conj Cells(conj NextPC(conj Advance Logic.eq_refl))).
Qed.
Theorem redirected_step choices inputs initial before after records(old:IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.coupled choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 is_zero(Store.acc 1297%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 is_zero(Store.acc 1297%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices after))=true ->
 IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 Store.acc 46584%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=[::true] ->

 IMCExceptionRouting.IMCExceptionRouting.routing choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 (is_zero(Store.acc 1297%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices after))=true ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation (ActualFlatEdgeView.ActualFlatEdgeView.view_state (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))) ->
 inhabited (IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.coupled choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) after).

Proof.
 move=> Init LocalStep Run Link Eval Core AfterCore Startup Redirect Boundary NextBank.
 pose base:=IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.project _ _ _ _ old.
 pose j:=IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ base.
 have Legal:=proj1 LocalStep. have Normal:=proj1 (proj2 LocalStep).
 have [owner [r [Retire [Receipt _]]]]:=IMCRedirectActualReceipt.IMCRedirectActualReceipt.actual_receipt
    choices inputs initial before records Run Core Redirect.
 have CheckOwner:EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)=Some owner.
 { rewrite (IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.checker_tokens _ _ _ _ _ Link). exact Retire. }
 have [_ WB]:=IMCExceptionObservedHead.IMCExceptionObservedHead.frontier_at_checker
   _ _ _ _ _ _ old owner Run Link Eval Boundary AfterCore CheckOwner.
 have [c [rest [Shape [Stage PC]]]]:=IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.writeback_source _ _ _ _ _ j owner WB.
 have Owner:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_owner c=Some owner
    by rewrite /IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_owner Stage.
 have Future:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Run Link Eval.
 have Seen:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.wb_observed choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before owner.
 { exists after. eexists. exact(conj Future(conj Link(conj CheckOwner AfterCore))). }
 have Head:=IMCExceptionObservedHead.IMCExceptionObservedHead.actual_head _ _ _ _ old c rest owner Core Boundary Shape Owner Seen.
 have OwnerPC:=Logic.eq_trans PC Head.
 have FetchClear:is_zero (Store.acc 46594%num (IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true
   by rewrite (FetchResetAliases.FetchResetAliases.pc_reset_equal (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)).
 have [next [Cells [Pending [Plain [NextPC Advance]]]]]:=actual_joint_with_even_receipt
    choices inputs initial before after records _ j Init LocalStep Run Link Eval Core AfterCore FetchClear Redirect OwnerPC
    (IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.bank _ _ _ _ old Core)
    (fun o t Ret Rc=>IMCExceptionOrdinaryEven.IMCExceptionOrdinaryEven.actual_even
        choices inputs initial before records o t Init Legal Startup Normal Run Ret Rc Redirect).
 have Canceled:IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=true by rewrite/IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel/IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store Redirect /= orbT.
 have [result [Empty [Cursor [Replay Ledger]]]]:=assemble_witness choices initial _ before after records base next Run Link Eval Canceled Cells Pending Plain NextPC Advance.
 have Here:=IMCExceptionObservedHead.IMCExceptionObservedHead.ordinary_birth choices inputs initial before after records owner r
   (IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes (IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.ledger _ _ _ _ result))
   Init Legal Startup Run Link Eval Normal Retire Receipt Redirect.
 rewrite /IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance AfterCore Retire Receipt in Replay.
 constructor. apply(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.install _ _ _ _ result);last exact NextBank.
 move=>_. injection Replay as First Last. rewrite First Last Empty Cursor. exact Here.
Qed.
End IMCExceptionNormalRedirect.
