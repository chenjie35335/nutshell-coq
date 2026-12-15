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
Module IMCPCReceiptCausalProvenance.
Import IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.

Inductive receipt_entry choices initial whole(parent:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)(expected:bits):Prop:=
| actual_jalr:forall retired after records entry last origins items sources owners owner receipt,
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole retired records ->FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole retired entry last origins items sources owners ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole retired after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices retired)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 owners owner=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent,IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent) ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices retired=Some owner ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices retired owner=Some receipt ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jalr(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=true ->is_zero(Store.acc 46584%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices retired))=true ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_saved_target receipt=low 39(Store.acc 51298%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)) ->
 lsb(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_saved_target receipt)=true ->low 39 expected=low 39(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt) ->
 receipt_entry choices initial whole parent expected.
Inductive route choices initial whole(parent first:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):bits->bits->seq IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_cause->Prop:=
| physical:forall expected cursor causes,IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.route choices initial whole parent first expected cursor causes ->route choices initial whole parent first expected cursor causes
| normalized_receipt:forall expected raw cursor causes,
 receipt_entry choices initial whole parent expected ->
 low 39 raw=low 39(Store.acc 51298%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)) ->
 IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.route choices initial whole parent first raw cursor causes ->route choices initial whole parent first expected cursor causes.
Theorem route_sources choices initial whole parent first expected cursor causes:
 route choices initial whole parent first expected cursor causes ->forall cause,List.In cause causes ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_sources choices initial whole cause.
Proof.
 move=>Route. destruct Route as[e a cs Actual|e raw a cs Receipt Raw Actual];
 exact(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.route_sources choices initial whole parent first _ _ _ Actual).
Qed.
Definition pending choices initial whole current expected cursor cause:Prop:=
 exists parent first source_expected source_cursor causes,
 route choices initial whole parent first source_expected source_cursor causes /\
 IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_span choices initial whole first current /\List.In cause causes /\
 low 39 expected=low 39 source_expected /\low 39 cursor=low 39 source_cursor.
Definition cell_fact choices initial whole expected(c:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell)cause:Prop:=
 exists parent first child records source_expected source_cursor causes,
 route choices initial whole parent first source_expected source_cursor causes /\IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_span choices initial whole first child /\
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole child records /\IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices child) /\
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c = EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices child /\IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store c=IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices child /\
 List.In cause causes /\low 39 expected=low 39 source_expected /\IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc c=low 39 source_cursor.
Definition instance choices initial whole(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):IMCPCJointSchema.IMCPCJointSchema.provenance:=
 {|IMCPCJointSchema.IMCPCJointSchema.cell_origin:=fun c cause=>exists expected,cell_fact choices initial whole expected c cause;
 IMCPCJointSchema.IMCPCJointSchema.cell_explains:=cell_fact choices initial whole;
 IMCPCJointSchema.IMCPCJointSchema.pending_origin:=fun cause=>exists expected cursor,pending choices initial whole current expected cursor cause;
 IMCPCJointSchema.IMCPCJointSchema.tail_explains:=pending choices initial whole current;
 IMCPCJointSchema.IMCPCJointSchema.blocked_tail:=IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.blocked choices initial whole current|}.
Theorem pending_transport choices initial whole before after expected cursor cause:
 pending choices initial whole before expected cursor cause ->IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_span choices initial whole before after ->
 pending choices initial whole after expected cursor cause.
Proof.
 move=>[parent[first[e[a[causes[Route[Quiet[Member[Expected Cursor]]]]]]]]]Path0.
 exists parent,first,e,a,causes. split;first exact Route. split.
 - exact(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_trans choices initial whole first before after Quiet Path0).
 - exact(conj Member(conj Expected Cursor)).
Qed.
Theorem capture_transfer choices initial whole child records expected cursor cause stage causes:
 pending choices initial whole child expected cursor cause ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole child records ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices child) ->low 39(Store.acc 51299%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices child))=low 39 cursor ->
 cell_fact choices initial whole expected(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.CFCell(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices child)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices child)stage causes)cause.
Proof.
 move=>[parent[first[e[a[routecauses[Route[Quiet[Member[Expected Cursor]]]]]]]]]Run Capture PC.
 exists parent,first,child,records,e,a,routecauses.
 split;first exact Route. split;first exact Quiet. split;first exact Run. split;first exact Capture.
 split;first reflexivity. split;first reflexivity. split;first exact Member. split;first exact Expected.
 change(low 39(Store.acc 51299%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices child))=low 39 a). by rewrite PC Cursor.
Qed.
End IMCPCReceiptCausalProvenance.
