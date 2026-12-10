From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IMPCConcreteCausalLedger IMPCJointSchema IMPCExpectedCursorLedger IMNoExceptionExecutionDomain IMPCJointInvariantDraft.
From NutProof Require IMPCSchemaHeadView IMPCHeadActualOwnerPC IMRedirectActualReceipt IMRedirectReceiptSuccessor IMRedirectCursorStep IMRedirectLiveStep.
From NutProof Require IMPCExecutionCoupledState IMPCReceiptLedgerLift.
From NutProof Require IMRedirectEvenReceipt.
Module IMPCExecutionNormalRedirectWitness.
Module Routes:=IMPCActualCausalRoutes.IMPCActualCausalRoutes.
Module EC:=IMPCExecutionCoupledState.IMPCExecutionCoupledState.
Module Gen:=IMPCGeneratedCausalLedger.IMPCGeneratedCausalLedger.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module K:=IMPCJointSchema.IMPCJointSchema.
Module Concrete:=IMPCConcreteCausalLedger.IMPCConcreteCausalLedger.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Module W:=IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.
Theorem actual_joint_with_even_receipt choices inputs initial before after records provenance
 (joint:K.joint choices initial(Prefix.samples inputs)before provenance):
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->S.execution choices initial(Prefix.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))=true ->
 is_zero(Store.acc 46594%num(A.lane_store(P.actual choices before)))=true ->
 Store.acc 46584%num(A.lane_store(P.actual choices before))=[::true] ->
 low 39(Store.acc 7919%num(A.lane_store(P.actual choices before)))=low 39(K.expected _ _ _ _ _ joint) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(V.view_state(P.actual choices before)) ->
 (forall owner receipt,E.retire_owner choices before=Some owner ->E.actual_receipt choices before owner=Some receipt ->lsb(low 39(Store.acc 46586%num(A.lane_store(P.actual choices before))))=false ->E.retired_successor receipt=low 39(Store.acc 46586%num(A.lane_store(P.actual choices before)))) ->
 exists next:K.joint choices initial(Prefix.samples inputs)after(Routes.instance choices initial(Prefix.samples inputs)after),
 K.cells _ _ _ _ _ next=[::] /\K.cursor_causes _ _ _ _ _ next=[::] /\EC.plain_cursor(K.cursor _ _ _ _ _ next) /\
 J.next_cf_pc(K.cursor _ _ _ _ _ next)=low 39(Store.acc 46586%num(A.lane_store(P.actual choices before))) /\
 (K.expected _ _ _ _ _ next,K.last_retired _ _ _ _ _ next)=E.advance choices before after(K.expected _ _ _ _ _ joint)(K.last_retired _ _ _ _ _ joint).
Proof.
 move=>Init Domain Past Link Eval Clear AfterClear FetchClear Redirect OwnerPC Bank EvenReceipt.
 have[owner[receipt[Retire[Receipt[Advance[Target Match]]]]]]:=IMRedirectReceiptSuccessor.IMRedirectReceiptSuccessor.actual_reference_successor choices inputs initial before after records(K.expected _ _ _ _ _ joint)(K.last_retired _ _ _ _ _ joint)Init Domain Past Link Eval Clear AfterClear Redirect(K.expected_reference _ _ _ _ _ joint)OwnerPC Bank.
 have Replay:=E.next choices initial(Prefix.samples inputs)before after(K.expected _ _ _ _ _ joint)(K.last_retired _ _ _ _ _ joint)records(K.actual_effect_replay _ _ _ _ _ joint)Past Link Eval.
 rewrite Advance in Replay.
 have IM:=D.im_domain choices initial(Prefix.samples inputs)Domain.
 have[cache1[relay1[q1[PhysicalHistory[Queued[FetchPC Cursor]]]]]]:=IMRedirectCursorStep.IMRedirectCursorStep.actual_step choices _ initial(Prefix.samples inputs)before after records(K.cache _ _ _ _ _ joint)(K.relay _ _ _ _ _ joint)(K.physical_q _ _ _ _ _ joint)(K.physical_seed _ _ _ _ _ joint)(K.pending _ _ _ _ _ joint)Init IM Past(K.physical_history _ _ _ _ _ joint)Link FetchClear Redirect.
 have[origins1[sources1[owners1[Frontend LiveEmpty]]]]:=IMRedirectLiveStep.IMRedirectLiveStep.actual_step choices initial(Prefix.samples inputs)before after(K.front_entry _ _ _ _ _ joint)(K.front_last _ _ _ _ _ joint)(K.front_origins _ _ _ _ _ joint)(K.front_items _ _ _ _ _ joint)(K.front_sources _ _ _ _ _ joint)(K.owners _ _ _ _ _ joint)(K.frontend_history _ _ _ _ _ joint)Link Eval Redirect.
 have Tokens:T.ex_token(P.tokens choices after)=None /\T.wb_token(P.tokens choices after)=None.
 { destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache0 query output v0 v1 Actual Prefix Known].
   exact(FetchRedirectPipelineCancellation.FetchRedirectPipelineCancellation.next_slots_empty v0 k tok Redirect). }
 unshelve refine(ex_intro _ {|K.expected:=E.retired_successor receipt;K.last_retired:=Some receipt;
 K.actual_effect_replay:=Replay;K.expected_reference:=Match;
 K.cache:=cache1;K.relay:=relay1;K.physical_q:=q1;K.physical_seed:=K.physical_seed _ _ _ _ _ joint;K.pending:=None;K.physical_history:=PhysicalHistory;
 K.owners:=owners1;K.front_entry:=None;K.front_last:=K.front_last _ _ _ _ _ joint;K.front_origins:=origins1;K.front_items:=[::];K.front_sources:=sources1;K.frontend_history:=Frontend;
 K.cells:=[::];K.cursor:=J.AwaitInput(low 39(Store.acc 46586%num(A.lane_store(P.actual choices before))));K.cursor_causes:=[::]|} (conj Logic.eq_refl(conj Logic.eq_refl(conj I(conj (low_low (Store.acc 46586%num(A.lane_store(P.actual choices before))) (leqnn 39)) (Logic.eq_sym Advance)))))).
 - exact(Logic.eq_sym LiveEmpty).
 - by move=>c Member;inversion Member.
 - constructor.
 - by move=>other Slot;rewrite(proj2 Tokens)in Slot.
 - by move=>other Slot;rewrite(proj1 Tokens)in Slot.
 - exact Cursor.
 - by move=>c Member;inversion Member.
 - by move=>cause Member;inversion Member.
 - move=>Ignored.
   case Odd:(lsb(low 39(Store.acc 46586%num(A.lane_store(P.actual choices before))))).
   + right;right.
     change(Routes.blocked choices initial(Prefix.samples inputs)after(E.retired_successor receipt)(low 39(low 39(Store.acc 46586%num(A.lane_store(P.actual choices before)))))).
     exact(Routes.actual_odd choices initial(Prefix.samples inputs)after(E.retired_successor receipt)
       (low 39(low 39(Store.acc 46586%num(A.lane_store(P.actual choices before)))))
       (head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))cache1 relay1 q1(K.physical_seed _ _ _ _ _ joint)None
       (low 39(Store.acc 46586%num(A.lane_store(P.actual choices before)))) Init IM PhysicalHistory Cursor Odd (low_low (low 39(Store.acc 46586%num(A.lane_store(P.actual choices before)))) (leqnn 39))).
   + left.
     rewrite(EvenReceipt owner receipt Retire Receipt Odd). by rewrite !(low_low _(leqnn 39)).
Qed.

Theorem assemble choices initial whole before after records
 (state:EC.coupled choices initial whole before)
 (next:K.joint choices initial whole after(Routes.instance choices initial whole after)):
 S.execution choices initial whole before records ->
 P.link Q.LoadQueue choices initial whole before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 IMFetchActivePendingStep.IMFetchActivePendingStep.cancel(Concrete.point_store choices before)=true ->
 K.cells _ _ _ _ _ next=[::] ->K.cursor_causes _ _ _ _ _ next=[::] ->EC.plain_cursor(K.cursor _ _ _ _ _ next) ->
 inhabited(EC.coupled choices initial whole after).
Proof.
 move=>Past Link Eval Canceled Cells Pending Plain.
 constructor. refine {|EC.ledger:=Gen.advance(P.cycle choices before)(Concrete.point_store choices before)(EC.ledger _ _ _ _ state);
 EC.generated:=Gen.next choices initial whole before after(EC.ledger _ _ _ _ state)records(EC.generated _ _ _ _ state)Past Link Eval;
 EC.joint:=IMPCReceiptLedgerLift.IMPCReceiptLedgerLift.joint_lift choices initial whole after next;EC.cursor_plain:=Plain|}.
 - move=>c Member. change(List.In c(K.cells _ _ _ _ _ next))in Member. rewrite Cells in Member. exact(False_rect _ Member).
 - change(K.cursor_causes _ _ _ _ _ next=Gen.pending_causes(Gen.advance(P.cycle choices before)(Concrete.point_store choices before)(EC.ledger _ _ _ _ state))).
   rewrite Pending(Gen.canceled_pending _ _ _ Canceled). reflexivity.
 - move=>cause Member. rewrite(Gen.canceled_pending _ _ _ Canceled)in Member. exact(False_rect _ Member).
 - change(EC.physical_suffix choices initial whole after(K.cells _ _ _ _ _ next)(J.next_cf_pc(K.cursor _ _ _ _ _ next))(Gen.pending_causes(Gen.advance(P.cycle choices before)(Concrete.point_store choices before)(EC.ledger _ _ _ _ state)))).
   rewrite/EC.physical_suffix Cells. exact I.
 - change(IMPCActualSuccessorLedger.IMPCActualSuccessorLedger.chain choices initial whole after(K.cells _ _ _ _ _ next)(J.next_cf_pc(K.cursor _ _ _ _ _ next))(Gen.pending_causes(Gen.advance(P.cycle choices before)(Concrete.point_store choices before)(EC.ledger _ _ _ _ state)))).
   rewrite Cells. exact I.
Qed.
Theorem actual_observed_with_even_receipt choices inputs initial before after records provenance
 (joint:K.joint choices initial(Prefix.samples inputs)before provenance):
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->S.execution choices initial(Prefix.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))=true ->
 is_zero(Store.acc 46594%num(A.lane_store(P.actual choices before)))=true ->
 Store.acc 46584%num(A.lane_store(P.actual choices before))=[::true] ->
 (forall c,List.In c(K.cells _ _ _ _ _ joint) ->J.observed_raw_compatibility choices initial(Prefix.samples inputs)before c) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(V.view_state(P.actual choices before)) ->
 (forall owner receipt,E.retire_owner choices before=Some owner ->E.actual_receipt choices before owner=Some receipt ->lsb(low 39(Store.acc 46586%num(A.lane_store(P.actual choices before))))=false ->E.retired_successor receipt=low 39(Store.acc 46586%num(A.lane_store(P.actual choices before)))) ->
 exists next:K.joint choices initial(Prefix.samples inputs)after(Routes.instance choices initial(Prefix.samples inputs)after),
 K.cells _ _ _ _ _ next=[::] /\K.cursor_causes _ _ _ _ _ next=[::] /\EC.plain_cursor(K.cursor _ _ _ _ _ next) /\
 J.next_cf_pc(K.cursor _ _ _ _ _ next)=low 39(Store.acc 46586%num(A.lane_store(P.actual choices before))) /\
 (K.expected _ _ _ _ _ next,K.last_retired _ _ _ _ _ next)=E.advance choices before after(K.expected _ _ _ _ _ joint)(K.last_retired _ _ _ _ _ joint).
Proof.
 move=>Init Domain Past Link Eval Clear AfterClear FetchClear Redirect Compatible Bank EvenReceipt.
 have[owner[receipt[Retire[Receipt More]]]]:=IMRedirectActualReceipt.IMRedirectActualReceipt.actual_receipt choices inputs initial before records Past Clear Redirect.
 have WBReset:is_zero(Store.acc 7922%num(A.lane_store(P.actual choices before)))=true.
 { unfold E.retire_owner in Retire. case Reset:(is_zero(Store.acc 7922%num(A.lane_store(P.actual choices before))))in Retire;first exact Reset. discriminate Retire. }
 have WB:T.wb_token(P.tokens choices before)=Some owner by move:Retire;rewrite/E.retire_owner WBReset.
 have OwnerPC:=IMPCHeadActualOwnerPC.IMPCHeadActualOwnerPC.actual_owner_pc choices initial(Prefix.samples inputs)before after records(IMPCSchemaHeadView.IMPCSchemaHeadView.view_of _ _ _ _ _ joint)owner Past Link Eval Clear AfterClear WB Compatible.
 exact(actual_joint_with_even_receipt choices inputs initial before after records provenance joint Init Domain Past Link Eval Clear AfterClear FetchClear Redirect OwnerPC Bank EvenReceipt).
Qed.

Theorem actual_step_with_even_receipt choices inputs initial before after records
 (state:EC.coupled choices initial(Prefix.samples inputs)before):
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->S.execution choices initial(Prefix.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))=true ->
 is_zero(Store.acc 46594%num(A.lane_store(P.actual choices before)))=true ->
 Store.acc 46584%num(A.lane_store(P.actual choices before))=[::true] ->
 (forall c,List.In c(K.cells _ _ _ _ _ (EC.joint _ _ _ _ state)) ->J.observed_raw_compatibility choices initial(Prefix.samples inputs)before c) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(V.view_state(P.actual choices before)) ->
 (forall owner receipt,E.retire_owner choices before=Some owner ->E.actual_receipt choices before owner=Some receipt ->lsb(low 39(Store.acc 46586%num(A.lane_store(P.actual choices before))))=false ->E.retired_successor receipt=low 39(Store.acc 46586%num(A.lane_store(P.actual choices before)))) ->
 inhabited(EC.coupled choices initial(Prefix.samples inputs)after).
Proof.
 move=>Init Domain Past Link Eval Clear AfterClear FetchClear Redirect Compatible Bank EvenReceipt.
 have[next[Cells[Pending[Plain[NextPC Advance]]]]]:=actual_observed_with_even_receipt choices inputs initial before after records
 (IMPCReceiptCausalProvenance.IMPCReceiptCausalProvenance.instance choices initial(Prefix.samples inputs)before)(EC.joint _ _ _ _ state)
 Init Domain Past Link Eval Clear AfterClear FetchClear Redirect Compatible Bank EvenReceipt.
 have Canceled:IMFetchActivePendingStep.IMFetchActivePendingStep.cancel(Concrete.point_store choices before)=true by rewrite/IMFetchActivePendingStep.IMFetchActivePendingStep.cancel/Concrete.point_store Redirect /= orbT.
 exact(assemble choices initial(Prefix.samples inputs)before after records state next Past Link Eval Canceled Cells Pending Plain).
Qed.
Theorem assemble_witness choices initial whole before after records
 (state:EC.coupled choices initial whole before)
 (next:K.joint choices initial whole after(Routes.instance choices initial whole after)):
 S.execution choices initial whole before records ->
 P.link Q.LoadQueue choices initial whole before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 IMFetchActivePendingStep.IMFetchActivePendingStep.cancel(Concrete.point_store choices before)=true ->
 K.cells _ _ _ _ _ next=[::] ->K.cursor_causes _ _ _ _ _ next=[::] ->EC.plain_cursor(K.cursor _ _ _ _ _ next) ->
 J.next_cf_pc(K.cursor _ _ _ _ _ next)=low 39(Store.acc 46586%num(A.lane_store(P.actual choices before))) ->
 (K.expected _ _ _ _ _ next,K.last_retired _ _ _ _ _ next)=E.advance choices before after(K.expected _ _ _ _ _(EC.joint _ _ _ _ state))(K.last_retired _ _ _ _ _(EC.joint _ _ _ _ state)) ->
 exists result:EC.coupled choices initial whole after,
 K.cells _ _ _ _ _(EC.joint _ _ _ _ result)=[::] /\
 J.next_cf_pc(K.cursor _ _ _ _ _(EC.joint _ _ _ _ result))=low 39(Store.acc 46586%num(A.lane_store(P.actual choices before))) /\
 (K.expected _ _ _ _ _(EC.joint _ _ _ _ result),K.last_retired _ _ _ _ _(EC.joint _ _ _ _ result))=E.advance choices before after(K.expected _ _ _ _ _(EC.joint _ _ _ _ state))(K.last_retired _ _ _ _ _(EC.joint _ _ _ _ state)) /\
 EC.ledger _ _ _ _ result=Gen.advance(P.cycle choices before)(Concrete.point_store choices before)(EC.ledger _ _ _ _ state).

Proof.
 move=>Past Link Eval Canceled Cells Pending Plain NextPC Advance.
 unshelve refine(ex_intro _ {|EC.ledger:=Gen.advance(P.cycle choices before)(Concrete.point_store choices before)(EC.ledger _ _ _ _ state);
 EC.generated:=Gen.next choices initial whole before after(EC.ledger _ _ _ _ state)records(EC.generated _ _ _ _ state)Past Link Eval;
 EC.joint:=IMPCReceiptLedgerLift.IMPCReceiptLedgerLift.joint_lift choices initial whole after next;EC.cursor_plain:=Plain|} _).
 - move=>c Member. change(List.In c(K.cells _ _ _ _ _ next))in Member. rewrite Cells in Member. exact(False_rect _ Member).
 - change(K.cursor_causes _ _ _ _ _ next=Gen.pending_causes(Gen.advance(P.cycle choices before)(Concrete.point_store choices before)(EC.ledger _ _ _ _ state))).
   rewrite Pending(Gen.canceled_pending _ _ _ Canceled). reflexivity.
 - move=>cause Member. rewrite(Gen.canceled_pending _ _ _ Canceled)in Member. exact(False_rect _ Member).
 - change(EC.physical_suffix choices initial whole after(K.cells _ _ _ _ _ next)(J.next_cf_pc(K.cursor _ _ _ _ _ next))(Gen.pending_causes(Gen.advance(P.cycle choices before)(Concrete.point_store choices before)(EC.ledger _ _ _ _ state)))).
   rewrite/EC.physical_suffix Cells. exact I.
 - change(IMPCActualSuccessorLedger.IMPCActualSuccessorLedger.chain choices initial whole after(K.cells _ _ _ _ _ next)(J.next_cf_pc(K.cursor _ _ _ _ _ next))(Gen.pending_causes(Gen.advance(P.cycle choices before)(Concrete.point_store choices before)(EC.ledger _ _ _ _ state)))).
   rewrite Cells. exact I.
 - exact(conj Cells(conj NextPC(conj Advance Logic.eq_refl))).
Qed.
Theorem actual_step_witness_with_even_receipt choices inputs initial before after records
 (state:EC.coupled choices initial(Prefix.samples inputs)before):
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->S.execution choices initial(Prefix.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))=true ->
 is_zero(Store.acc 46594%num(A.lane_store(P.actual choices before)))=true ->
 Store.acc 46584%num(A.lane_store(P.actual choices before))=[::true] ->
 (forall c,List.In c(K.cells _ _ _ _ _ (EC.joint _ _ _ _ state)) ->J.observed_raw_compatibility choices initial(Prefix.samples inputs)before c) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(V.view_state(P.actual choices before)) ->
 (forall owner receipt,E.retire_owner choices before=Some owner ->E.actual_receipt choices before owner=Some receipt ->lsb(low 39(Store.acc 46586%num(A.lane_store(P.actual choices before))))=false ->E.retired_successor receipt=low 39(Store.acc 46586%num(A.lane_store(P.actual choices before)))) ->
 exists result:EC.coupled choices initial (Prefix.samples inputs) after,
 K.cells _ _ _ _ _(EC.joint _ _ _ _ result)=[::] /\
 J.next_cf_pc(K.cursor _ _ _ _ _(EC.joint _ _ _ _ result))=low 39(Store.acc 46586%num(A.lane_store(P.actual choices before))) /\
 (K.expected _ _ _ _ _(EC.joint _ _ _ _ result),K.last_retired _ _ _ _ _(EC.joint _ _ _ _ result))=E.advance choices before after(K.expected _ _ _ _ _(EC.joint _ _ _ _ state))(K.last_retired _ _ _ _ _(EC.joint _ _ _ _ state)) /\
 EC.ledger _ _ _ _ result=Gen.advance(P.cycle choices before)(Concrete.point_store choices before)(EC.ledger _ _ _ _ state).

Proof.
 move=>Init Domain Past Link Eval Clear AfterClear FetchClear Redirect Compatible Bank EvenReceipt.
 have[next[Cells[Pending[Plain[NextPC Advance]]]]]:=actual_observed_with_even_receipt choices inputs initial before after records
 (IMPCReceiptCausalProvenance.IMPCReceiptCausalProvenance.instance choices initial(Prefix.samples inputs)before)(EC.joint _ _ _ _ state)
 Init Domain Past Link Eval Clear AfterClear FetchClear Redirect Compatible Bank EvenReceipt.
 have Canceled:IMFetchActivePendingStep.IMFetchActivePendingStep.cancel(Concrete.point_store choices before)=true by rewrite/IMFetchActivePendingStep.IMFetchActivePendingStep.cancel/Concrete.point_store Redirect /= orbT.
 exact(assemble_witness choices initial(Prefix.samples inputs)before after records state next Past Link Eval Canceled Cells Pending Plain NextPC Advance).
Qed.
Theorem actual_step choices inputs initial before after records
 (state:EC.coupled choices initial(Prefix.samples inputs)before):
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->S.execution choices initial(Prefix.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))=true ->
 is_zero(Store.acc 46594%num(A.lane_store(P.actual choices before)))=true ->
 Store.acc 46584%num(A.lane_store(P.actual choices before))=[::true] ->
 (forall c,List.In c(K.cells _ _ _ _ _ (EC.joint _ _ _ _ state)) ->J.observed_raw_compatibility choices initial(Prefix.samples inputs)before c) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(V.view_state(P.actual choices before)) ->
 inhabited(EC.coupled choices initial(Prefix.samples inputs)after).
Proof.
 move=>Init Domain Past Link Eval Clear AfterClear FetchClear Redirect Compatible Bank.
 apply(actual_step_with_even_receipt choices inputs initial before after records state Init Domain Past Link Eval Clear AfterClear FetchClear Redirect Compatible Bank).
 move=>owner receipt Retire Receipt Even.
 exact(IMRedirectEvenReceipt.IMRedirectEvenReceipt.actual_even choices inputs initial before records owner receipt Init Domain Past Retire Receipt Redirect Even).
Qed.
Theorem actual_step_witness choices inputs initial before after records
 (state:EC.coupled choices initial(Prefix.samples inputs)before):
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->S.execution choices initial(Prefix.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))=true ->
 is_zero(Store.acc 46594%num(A.lane_store(P.actual choices before)))=true ->
 Store.acc 46584%num(A.lane_store(P.actual choices before))=[::true] ->
 (forall c,List.In c(K.cells _ _ _ _ _ (EC.joint _ _ _ _ state)) ->J.observed_raw_compatibility choices initial(Prefix.samples inputs)before c) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(V.view_state(P.actual choices before)) ->
 exists result:EC.coupled choices initial (Prefix.samples inputs) after,
 K.cells _ _ _ _ _(EC.joint _ _ _ _ result)=[::] /\
 J.next_cf_pc(K.cursor _ _ _ _ _(EC.joint _ _ _ _ result))=low 39(Store.acc 46586%num(A.lane_store(P.actual choices before))) /\
 (K.expected _ _ _ _ _(EC.joint _ _ _ _ result),K.last_retired _ _ _ _ _(EC.joint _ _ _ _ result))=E.advance choices before after(K.expected _ _ _ _ _(EC.joint _ _ _ _ state))(K.last_retired _ _ _ _ _(EC.joint _ _ _ _ state)) /\
 EC.ledger _ _ _ _ result=Gen.advance(P.cycle choices before)(Concrete.point_store choices before)(EC.ledger _ _ _ _ state).

Proof.
 move=>Init Domain Past Link Eval Clear AfterClear FetchClear Redirect Compatible Bank.
 apply(actual_step_witness_with_even_receipt choices inputs initial before after records state Init Domain Past Link Eval Clear AfterClear FetchClear Redirect Compatible Bank).
 move=>owner receipt Retire Receipt Even.
 exact(IMRedirectEvenReceipt.IMRedirectEvenReceipt.actual_even choices inputs initial before records owner receipt Init Domain Past Retire Receipt Redirect Even).
Qed.
Print Assumptions actual_step_witness.
End IMPCExecutionNormalRedirectWitness.
