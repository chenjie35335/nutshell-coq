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
Module IMPCReceiptCausalProvenance.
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
Inductive receipt_entry choices initial whole(parent:P.point choices)(expected:bits):Prop:=
| actual_jalr:forall retired after records entry last origins items sources owners owner receipt,
 S.execution choices initial whole retired records ->G.flow choices initial whole retired entry last origins items sources owners ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole retired after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices retired)(P.inputs choices after)false=Some(P.states choices after) ->
 owners owner=Some(P.cycle choices parent,Debt.point_store choices parent) ->
 E.retire_owner choices retired=Some owner ->E.actual_receipt choices retired owner=Some receipt ->
 E.is_jalr(E.retired_code receipt)=true ->is_zero(Store.acc 46584%num(Debt.point_store choices retired))=true ->
 E.retired_saved_target receipt=low 39(Store.acc 51298%num(Debt.point_store choices parent)) ->
 lsb(E.retired_saved_target receipt)=true ->low 39 expected=low 39(E.retired_successor receipt) ->
 receipt_entry choices initial whole parent expected.
Inductive route choices initial whole(parent first:P.point choices):bits->bits->seq J.raw_cause->Prop:=
| physical:forall expected cursor causes,R.route choices initial whole parent first expected cursor causes ->route choices initial whole parent first expected cursor causes
| normalized_receipt:forall expected raw cursor causes,
 receipt_entry choices initial whole parent expected ->
 low 39 raw=low 39(Store.acc 51298%num(Debt.point_store choices parent)) ->
 R.route choices initial whole parent first raw cursor causes ->route choices initial whole parent first expected cursor causes.
Theorem route_sources choices initial whole parent first expected cursor causes:
 route choices initial whole parent first expected cursor causes ->forall cause,List.In cause causes ->J.raw_sources choices initial whole cause.
Proof.
 move=>Route. destruct Route as[e a cs Actual|e raw a cs Receipt Raw Actual];
 exact(R.route_sources choices initial whole parent first _ _ _ Actual).
Qed.
Definition pending choices initial whole current expected cursor cause:Prop:=
 exists parent first source_expected source_cursor causes,
 route choices initial whole parent first source_expected source_cursor causes /\
 Debt.safe_span choices initial whole first current /\List.In cause causes /\
 low 39 expected=low 39 source_expected /\low 39 cursor=low 39 source_cursor.
Definition cell_fact choices initial whole expected(c:J.cell)cause:Prop:=
 exists parent first child records source_expected source_cursor causes,
 route choices initial whole parent first source_expected source_cursor causes /\Debt.safe_span choices initial whole first child /\
 S.execution choices initial whole child records /\F.capturing(Debt.point_store choices child) /\
 J.capture_id c = P.cycle choices child /\J.capture_store c=Debt.point_store choices child /\
 List.In cause causes /\low 39 expected=low 39 source_expected /\J.cell_pc c=low 39 source_cursor.
Definition instance choices initial whole(current:P.point choices):K.provenance:=
 {|K.cell_origin:=fun c cause=>exists expected,cell_fact choices initial whole expected c cause;
 K.cell_explains:=cell_fact choices initial whole;
 K.pending_origin:=fun cause=>exists expected cursor,pending choices initial whole current expected cursor cause;
 K.tail_explains:=pending choices initial whole current;
 K.blocked_tail:=R.blocked choices initial whole current|}.
Theorem pending_transport choices initial whole before after expected cursor cause:
 pending choices initial whole before expected cursor cause ->Debt.safe_span choices initial whole before after ->
 pending choices initial whole after expected cursor cause.
Proof.
 move=>[parent[first[e[a[causes[Route[Quiet[Member[Expected Cursor]]]]]]]]]Path0.
 exists parent,first,e,a,causes. split;first exact Route. split.
 - exact(Debt.safe_trans choices initial whole first before after Quiet Path0).
 - exact(conj Member(conj Expected Cursor)).
Qed.
Theorem capture_transfer choices initial whole child records expected cursor cause stage causes:
 pending choices initial whole child expected cursor cause ->S.execution choices initial whole child records ->
 F.capturing(Debt.point_store choices child) ->low 39(Store.acc 51299%num(Debt.point_store choices child))=low 39 cursor ->
 cell_fact choices initial whole expected(J.CFCell(P.cycle choices child)(Debt.point_store choices child)stage causes)cause.
Proof.
 move=>[parent[first[e[a[routecauses[Route[Quiet[Member[Expected Cursor]]]]]]]]]Run Capture PC.
 exists parent,first,child,records,e,a,routecauses.
 split;first exact Route. split;first exact Quiet. split;first exact Run. split;first exact Capture.
 split;first reflexivity. split;first reflexivity. split;first exact Member. split;first exact Expected.
 change(low 39(Store.acc 51299%num(Debt.point_store choices child))=low 39 a). by rewrite PC Cursor.
Qed.
Print Assumptions route_sources.
End IMPCReceiptCausalProvenance.
