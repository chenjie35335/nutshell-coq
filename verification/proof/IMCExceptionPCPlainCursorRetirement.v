From NutProof Require IMCExceptionOrdinaryLink IMCExceptionPCOddReceiptEntry IMCExceptionPCSuccessorRetirement.
From NutProof Require FrontendIMCLegalInstructionDomain.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualRegisterLane EXMemoryReportExecutionAncestor FrontendDecoderOwnerLedger FrontendIMCLegalInstructionDomain IMCFetchActivePendingHistory IMCPCActualCausalRoutes IMCPCActualSuccessorLedger IMCPCExpectedCursorLedger IMCPCJointInvariantDraft IMCPCJointSchema IMCPCOddPlainCursor IMCPCPlainCursorNoCapture IMCPCReceiptCausalProvenance IMCPCReceiptLedgerLift LoRunPrefixSamples LoadSynchronizedReceiptExecution MemoryQueueControlEdge.

Module IMCExceptionPCPlainCursorRetirement.
Lemma pending_plain_chain choices reset_sample initial whole current records expected cursor debts cache relay q seed pending0 claim:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole current cache relay q seed pending0 ->
 IMCPCPlainCursorNoCapture.IMCPCPlainCursorNoCapture.plain_cursor claim ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices current q pending0 claim ->low 39 cursor=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim ->
 (exists causes,(forall cause,List.In cause causes ->List.In cause debts) /\
 (forall cause,List.In cause causes ->IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.pending choices initial whole current expected cursor cause) /\
 ((forall cause,List.In cause causes ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_compatibility cause) ->lsb(low 39 cursor)=true)) ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole current)expected[::]cursor debts.
Proof.
 move=>Init Domain Run History Kind Realized Cursor[causes[Inherited[Explains OddEnd]]].
 have[All|[cause[Member Bad]]]:=IMCExceptionPCOddReceiptEntry.IMCExceptionPCOddReceiptEntry.causes_good_or_bad causes.
 - have OddCursor:=OddEnd All.
   have OddClaim:lsb(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim)=true by rewrite -Cursor.
   have[anchor[Claim[Actual[OddAnchor Next]]]]:=IMCPCOddPlainCursor.IMCPCOddPlainCursor.actual_await_input choices initial whole current records q pending0 claim Run Kind Realized OddClaim.
   right;right. exact(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.actual_odd choices initial whole current expected cursor reset_sample cache relay q seed pending0 anchor Init Domain History Actual OddAnchor(Logic.eq_trans Cursor Next)).
 - right;left. exists cause. exact(conj(Inherited cause Member)(conj Bad(Explains cause Member))).
Qed.
Theorem actual_empty_remove choices inputs initial before after records entry last_entry origins items sources owners expected retired oldcursor debts owner receipt cache relay q seed pending0 claim:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::NutCoreModel.lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample NutCoreModel.lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before entry last_entry origins items sources owners ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::NutCoreModel.lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=Some owner ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt ->
 owners owner=Some(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id retired,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store retired) ->
 low 39(Store.acc 7919%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc retired ->
 is_zero(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.instance choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before)expected[::retired]oldcursor debts ->
 IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.chain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before[::retired]oldcursor debts ->
 IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before cache relay q seed pending0 ->
 IMCPCPlainCursorNoCapture.IMCPCPlainCursorNoCapture.plain_cursor claim ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices before q pending0 claim ->low 39 oldcursor=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before)(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt)[::]oldcursor debts.
Proof.
 move=>Init Domain Run Flow Link EvalAfter Retire Receipt Source PC NoRedirect Chain Ledger History Kind Realized Cursor.
 have Result:=IMCExceptionPCSuccessorRetirement.IMCExceptionPCSuccessorRetirement.actual_remove_here choices inputs initial before after records entry last_entry origins items sources owners expected retired[::]oldcursor debts owner receipt Init Domain Run Flow Link EvalAfter Retire Receipt Source PC NoRedirect Chain Ledger.
 destruct Result as[New|[Jalr[OddPrediction[Saved[ActualLedger Unequal]]]]].
 - exact(IMCPCReceiptLedgerLift.IMCPCReceiptLedgerLift.chain_lift _ _ _ _ _ _ _ _ New).
 - have RawOdd:lsb(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_saved_target receipt)=true by rewrite Saved.
   have Explained:=IMCExceptionPCOddReceiptEntry.IMCExceptionPCOddReceiptEntry.actual_pending_explanations choices inputs initial before after records entry last_entry origins items sources owners owner receipt retired oldcursor debts Init Domain Run Flow Link EvalAfter Source Retire Receipt Jalr NoRedirect RawOdd ActualLedger.
   exact(pending_plain_chain choices _ initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt)oldcursor debts cache relay q seed pending0 claim Init(proj1 Domain)Run History Kind Realized Cursor Explained).
Qed.
Theorem actual_remove_here choices inputs initial before after records entry last_entry origins items sources owners expected retired rest oldcursor debts owner receipt cache relay q seed pending0 claim:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::NutCoreModel.lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample NutCoreModel.lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before entry last_entry origins items sources owners ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::NutCoreModel.lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=Some owner ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt ->
 owners owner=Some(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id retired,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store retired) ->
 low 39(Store.acc 7919%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc retired ->
 is_zero(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.instance choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before)expected(retired::rest)oldcursor debts ->
 IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.chain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before(retired::rest)oldcursor debts ->
 IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before cache relay q seed pending0 ->
 IMCPCPlainCursorNoCapture.IMCPCPlainCursorNoCapture.plain_cursor claim ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices before q pending0 claim ->low 39 oldcursor=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before)(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt)rest oldcursor debts.
Proof.
 move=>Init Domain Run Flow Link EvalAfter Retire Receipt Source PC NoRedirect Chain Ledger History Kind Realized Cursor.
 destruct rest as[|child tail].
 - exact(actual_empty_remove choices inputs initial before after records entry last_entry origins items sources owners expected retired oldcursor debts owner receipt cache relay q seed pending0 claim Init Domain Run Flow Link EvalAfter Retire Receipt Source PC NoRedirect Chain Ledger History Kind Realized Cursor).
 - exact(IMCExceptionPCOddReceiptEntry.IMCExceptionPCOddReceiptEntry.actual_nonempty_remove_here choices inputs initial before after records entry last_entry origins items sources owners expected retired child tail oldcursor debts owner receipt Init Domain Run Flow Link EvalAfter Retire Receipt Source PC NoRedirect Chain Ledger).
Qed.
End IMCExceptionPCPlainCursorRetirement.
