From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCExpectedCursorLedger IMCFetchActivePendingHistory IMCFetchRequestSourceList FetchRequestSourceChainMath FrontendDecoderOwnerLedger IMWeakPCFrontier IMCNoExceptionExecutionDomain.
From NutProof Require IMCPCJointInvariantDraft.
From NutProof Require IMCPCJointHeadInterface.
From NutProof Require IMCPCJointInvariantV2 IMCIdleOddAnchorSpan IMCRedirectCursorStep IMCPCJointSchema IMCWait2RequestAnchorSpan IMCExtraSixRequestFirstCF IMCNoExceptionActualPoint IMCIdleWaitingCursor.
From NutProof Require IMCPCConcreteCausalLedger.
From NutProof Require IMCPCGeneratedCausalLedger IMCPCGeneratedRouteSound IMCEffectiveSixWait2BirthSound.
From NutProof Require IMCPCActualCausalRoutes.
Module IMCPCActualSuccessorLedger.
Import IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.

Definition selected_route choices initial whole parent first expected cursor debts:Prop:=
 exists route_expected route_cursor causes,
 IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.route choices initial whole parent first route_expected route_cursor causes /\
 low 39 expected=low 39 route_expected /\low 39 cursor=low 39 route_cursor /\
 (forall cause,List.In cause causes ->List.In cause debts).
Record exit_plan choices initial whole(parent first:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)(cursor:bits)(debts:seq IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_cause):Type:={
 source_ledger:IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.ledger;
 source_history:IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.history choices initial whole parent source_ledger;
 source_run:exists records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole parent records;
 source_link:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first;
 source_capture:IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent);
 source_debts:debts=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)(IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.saved_source source_ledger);
 prediction_path:selected_route choices initial whole parent first(Store.acc 51298%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))cursor debts;
 sequential_path:IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))=false ->
 selected_route choices initial whole parent first(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.sequential_pc(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))cursor debts
}.
Definition pending choices initial whole current(parent:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell)cursor debts:Prop:=
 exists producer first,
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id parent= EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices producer /\IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store parent=IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices producer /\
 inhabited(exit_plan choices initial whole producer first cursor debts) /\IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_span choices initial whole first current.
Definition adjacent choices initial whole(parent child:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell):Prop:=
 exists producer first captured records cursor,
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id parent= EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices producer /\IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store parent=IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices producer /\
 inhabited(exit_plan choices initial whole producer first cursor(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes child)) /\
 IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_span choices initial whole first captured /\LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole captured records /\
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices captured) /\IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id child= EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices captured /\
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store child=IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices captured /\IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc child=low 39 cursor.
Fixpoint chain choices initial whole current(cells:seq IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell)cursor debts:Prop:=
 match cells with
 |[::]=>True
 |parent::rest=>match rest with
  |[::]=>pending choices initial whole current parent cursor debts
  |child::_=>adjacent choices initial whole parent child /\chain choices initial whole current rest cursor debts
 end end.
Lemma pending_transport choices initial whole before after parent cursor debts:
 pending choices initial whole before parent cursor debts ->IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_span choices initial whole before after ->
 pending choices initial whole after parent cursor debts.
Proof.
 move=>[producer[first[Id[Store[Plan Span]]]]]Quiet.
 exists producer,first. exact(conj Id(conj Store(conj Plan(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_trans choices initial whole first before after Span Quiet)))).
Qed.
Lemma capture_transfer choices initial whole current records parent cursor debts stage:
 pending choices initial whole current parent cursor debts ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices current) ->low 39(Store.acc 51299%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices current))=low 39 cursor ->
 adjacent choices initial whole parent(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.CFCell(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices current)stage debts).
Proof.
 move=>[producer[first[Id[Store[Plan Span]]]]]Run Capture PC.
 exists producer,first,current,records,cursor.
 exact(conj Id(conj Store(conj Plan(conj Span(conj Run(conj Capture(conj Logic.eq_refl(conj Logic.eq_refl PC)))))))).
Qed.
Lemma remove_head choices initial whole current parent rest cursor debts:
 chain choices initial whole current(parent::rest)cursor debts ->chain choices initial whole current rest cursor debts.
Proof. case:rest=>[|child rest] /=;first by []. exact:proj2. Qed.
Lemma quiet_chain choices initial whole before after cells cursor debts:
 IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_span choices initial whole before after ->chain choices initial whole before cells cursor debts ->
 chain choices initial whole after cells cursor debts.
Proof.
 move=>Quiet. elim:cells=>[|parent rest IH] /=;first by [].
 case:rest IH=>[|child rest]IH /=.
 - exact(pending_transport choices initial whole before after parent cursor debts^~Quiet).
 - move=>[Head Tail]. exact(conj Head(IH Tail)).
Qed.
Theorem capture_append choices initial whole before after records cells oldcursor debts newcursor newdebts:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before) ->
 low 39(Store.acc 51299%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=low 39 oldcursor ->
 chain choices initial whole before cells oldcursor debts ->
 inhabited(exit_plan choices initial whole before after newcursor newdebts) ->
 chain choices initial whole after(cells++[::IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.CFCell(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Buffered debts])newcursor newdebts.
Proof.
 move=>Run Capture PC Chain Plan.
 have New:pending choices initial whole after(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.CFCell(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Buffered debts)newcursor newdebts.
 { exists before,after. exact(conj Logic.eq_refl(conj Logic.eq_refl(conj Plan(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_here choices initial whole after)))). }
 elim:cells Chain=>[|parent rest IH] /=;first by [].
 case:rest IH=>[|child rest]IH /=.
 - move=>Pending. exact(conj(capture_transfer choices initial whole before records parent oldcursor debts IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Buffered Pending Run Capture PC)New).
 - move=>[Head Tail]. exact(conj Head(IH Tail)).
Qed.
End IMCPCActualSuccessorLedger.
