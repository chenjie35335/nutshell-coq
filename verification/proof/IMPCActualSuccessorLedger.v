From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCExpectedCursorLedger IMFetchActivePendingHistory IMFetchRequestSourceList FetchRequestSourceChainMath FrontendDecoderOwnerLedger IMCFNoCaptureSpan IMWeakPCFrontier IMNoExceptionExecutionDomain.
From NutProof Require IMPCJointInvariantDraft.
From NutProof Require IMPCJointHeadInterface.
From NutProof Require IMPCJointInvariantV2 IMIdleOddAnchorSpan IMRedirectCursorStep IMPCJointSchema IMWait2RequestAnchorSpan IMExtraSixRequestFirstCF IMNoExceptionActualPoint IMIdleWaitingCursor.
From NutProof Require IMPCConcreteCausalLedger.
From NutProof Require IMPCGeneratedCausalLedger IMPCGeneratedRouteSound IMEffectiveSixWait2BirthSound.
From NutProof Require IMPCActualCausalRoutes.
Module IMPCActualSuccessorLedger.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Import J.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module L:=IMFetchRequestSourceList.IMFetchRequestSourceList.
Module M:=FetchRequestSourceChainMath.FetchRequestSourceChainMath.
Module F:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
Module Reach:=DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.
Module Width:=IMWeakPCFrontier.IMWeakPCFrontier.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module PH:=DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.
Module O:=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.

Module K:=IMPCJointSchema.IMPCJointSchema.
Module W:=IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.
Module Path:=IMWait2RequestAnchorSpan.IMWait2RequestAnchorSpan.
Module Cancel:=IMFetchActivePendingStep.IMFetchActivePendingStep.
Module Debt:=IMPCConcreteCausalLedger.IMPCConcreteCausalLedger.
Module Gen:=IMPCGeneratedCausalLedger.IMPCGeneratedCausalLedger.
Module Front:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module R:=IMPCActualCausalRoutes.IMPCActualCausalRoutes.
Definition selected_route choices initial whole parent first expected cursor debts:Prop:=
 exists route_expected route_cursor causes,
 R.route choices initial whole parent first route_expected route_cursor causes /\
 low 39 expected=low 39 route_expected /\low 39 cursor=low 39 route_cursor /\
 (forall cause,List.In cause causes ->List.In cause debts).
Record exit_plan choices initial whole(parent first:P.point choices)(cursor:bits)(debts:seq J.raw_cause):Type:={
 source_ledger:Gen.ledger;
 source_history:Gen.history choices initial whole parent source_ledger;
 source_run:exists records,S.execution choices initial whole parent records;
 source_link:P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first;
 source_capture:F.capturing(Debt.point_store choices parent);
 source_debts:debts=Gen.born(P.cycle choices parent)(Debt.point_store choices parent)(Gen.saved_source source_ledger);
 prediction_path:selected_route choices initial whole parent first(Store.acc 51298%num(Debt.point_store choices parent))cursor debts;
 sequential_path:E.is_bru(Store.acc 51300%num(Debt.point_store choices parent))=false ->
 selected_route choices initial whole parent first(Debt.plus4(Debt.point_store choices parent))cursor debts
}.
Definition pending choices initial whole current(parent:J.cell)cursor debts:Prop:=
 exists producer first,
 J.capture_id parent= P.cycle choices producer /\J.capture_store parent=Debt.point_store choices producer /\
 inhabited(exit_plan choices initial whole producer first cursor debts) /\Debt.safe_span choices initial whole first current.
Definition adjacent choices initial whole(parent child:J.cell):Prop:=
 exists producer first captured records cursor,
 J.capture_id parent= P.cycle choices producer /\J.capture_store parent=Debt.point_store choices producer /\
 inhabited(exit_plan choices initial whole producer first cursor(J.cell_causes child)) /\
 Debt.safe_span choices initial whole first captured /\S.execution choices initial whole captured records /\
 F.capturing(Debt.point_store choices captured) /\J.capture_id child= P.cycle choices captured /\
 J.capture_store child=Debt.point_store choices captured /\J.cell_pc child=low 39 cursor.
Fixpoint chain choices initial whole current(cells:seq J.cell)cursor debts:Prop:=
 match cells with
 |[::]=>True
 |parent::rest=>match rest with
  |[::]=>pending choices initial whole current parent cursor debts
  |child::_=>adjacent choices initial whole parent child /\chain choices initial whole current rest cursor debts
 end end.
Lemma pending_transport choices initial whole before after parent cursor debts:
 pending choices initial whole before parent cursor debts ->Debt.safe_span choices initial whole before after ->
 pending choices initial whole after parent cursor debts.
Proof.
 move=>[producer[first[Id[Store[Plan Span]]]]]Quiet.
 exists producer,first. exact(conj Id(conj Store(conj Plan(Debt.safe_trans choices initial whole first before after Span Quiet)))).
Qed.
Lemma capture_transfer choices initial whole current records parent cursor debts stage:
 pending choices initial whole current parent cursor debts ->S.execution choices initial whole current records ->
 F.capturing(Debt.point_store choices current) ->low 39(Store.acc 51299%num(Debt.point_store choices current))=low 39 cursor ->
 adjacent choices initial whole parent(J.CFCell(P.cycle choices current)(Debt.point_store choices current)stage debts).
Proof.
 move=>[producer[first[Id[Store[Plan Span]]]]]Run Capture PC.
 exists producer,first,current,records,cursor.
 exact(conj Id(conj Store(conj Plan(conj Span(conj Run(conj Capture(conj Logic.eq_refl(conj Logic.eq_refl PC)))))))).
Qed.
Lemma remove_head choices initial whole current parent rest cursor debts:
 chain choices initial whole current(parent::rest)cursor debts ->chain choices initial whole current rest cursor debts.
Proof. case:rest=>[|child rest] /=;first by []. exact:proj2. Qed.
Lemma quiet_chain choices initial whole before after cells cursor debts:
 Debt.safe_span choices initial whole before after ->chain choices initial whole before cells cursor debts ->
 chain choices initial whole after cells cursor debts.
Proof.
 move=>Quiet. elim:cells=>[|parent rest IH] /=;first by [].
 case:rest IH=>[|child rest]IH /=.
 - exact(pending_transport choices initial whole before after parent cursor debts^~Quiet).
 - move=>[Head Tail]. exact(conj Head(IH Tail)).
Qed.
Theorem capture_append choices initial whole before after records cells oldcursor debts newcursor newdebts:
 S.execution choices initial whole before records ->F.capturing(Debt.point_store choices before) ->
 low 39(Store.acc 51299%num(Debt.point_store choices before))=low 39 oldcursor ->
 chain choices initial whole before cells oldcursor debts ->
 inhabited(exit_plan choices initial whole before after newcursor newdebts) ->
 chain choices initial whole after(cells++[::J.CFCell(P.cycle choices before)(Debt.point_store choices before)J.Buffered debts])newcursor newdebts.
Proof.
 move=>Run Capture PC Chain Plan.
 have New:pending choices initial whole after(J.CFCell(P.cycle choices before)(Debt.point_store choices before)J.Buffered debts)newcursor newdebts.
 { exists before,after. exact(conj Logic.eq_refl(conj Logic.eq_refl(conj Plan(Debt.safe_here choices initial whole after)))). }
 elim:cells Chain=>[|parent rest IH] /=;first by [].
 case:rest IH=>[|child rest]IH /=.
 - move=>Pending. exact(conj(capture_transfer choices initial whole before records parent oldcursor debts J.Buffered Pending Run Capture PC)New).
 - move=>[Head Tail]. exact(conj Head(IH Tail)).
Qed.
Print Assumptions capture_append.
End IMPCActualSuccessorLedger.
