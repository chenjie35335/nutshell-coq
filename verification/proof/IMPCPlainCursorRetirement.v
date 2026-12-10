From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCOddPlainCursor IMPCOddReceiptEntry IMPCSuccessorRetirement IMPCReceiptLedgerLift IMCFCapturePCEven IMPCReceiptCausalProvenance IMPCActualSuccessorLedger IMBRUCurrentReceiptNoRedirect.
Module IMPCPlainCursorRetirement.
Module X:=IMPCReceiptCausalProvenance.IMPCReceiptCausalProvenance.
Module SL:=IMPCActualSuccessorLedger.IMPCActualSuccessorLedger.
Module R:=IMPCActualCausalRoutes.IMPCActualCausalRoutes.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module Debt:=IMPCConcreteCausalLedger.IMPCConcreteCausalLedger.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module F:=LoFormalExpr.LoFormalExpr.
Module C:=LoCircuit.LoCircuit.
Module Eval:=LoFormalCircuit.LoFormalCircuit.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Module Odd:=IMPCOddReceiptEntry.IMPCOddReceiptEntry.
Module Plain:=IMPCPlainCursorNoCapture.IMPCPlainCursorNoCapture.
Lemma pending_plain_chain choices reset_sample initial whole current records expected cursor debts cache relay q seed pending0 claim:
 Eval.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain choices initial whole ->
 S.execution choices initial whole current records ->
 IMFetchActivePendingHistory.IMFetchActivePendingHistory.history choices initial whole current cache relay q seed pending0 ->
 Plain.plain_cursor claim ->J.cursor_realized choices current q pending0 claim ->low 39 cursor=J.next_cf_pc claim ->
 (exists causes,(forall cause,List.In cause causes ->List.In cause debts) /\
 (forall cause,List.In cause causes ->X.pending choices initial whole current expected cursor cause) /\
 ((forall cause,List.In cause causes ->J.raw_compatibility cause) ->lsb(low 39 cursor)=true)) ->
 IMPCJointSchema.IMPCJointSchema.cells_from(X.instance choices initial whole current)expected[::]cursor debts.
Proof.
 move=>Init Domain Run History Kind Realized Cursor[causes[Inherited[Explains OddEnd]]].
 have[All|[cause[Member Bad]]]:=Odd.causes_good_or_bad causes.
 - have OddCursor:=OddEnd All.
   have OddClaim:lsb(J.next_cf_pc claim)=true by rewrite -Cursor.
   have[anchor[Claim[Actual[OddAnchor Next]]]]:=IMPCOddPlainCursor.IMPCOddPlainCursor.actual_await_input choices initial whole current records q pending0 claim Run Kind Realized OddClaim.
   right;right. exact(R.actual_odd choices initial whole current expected cursor reset_sample cache relay q seed pending0 anchor Init Domain History Actual OddAnchor(Logic.eq_trans Cursor Next)).
 - right;left. exists cause. exact(conj(Inherited cause Member)(conj Bad(Explains cause Member))).
Qed.
Theorem actual_empty_remove choices inputs initial before after records entry last_entry origins items sources owners expected retired oldcursor debts owner receipt cache relay q seed pending0 claim:
 Eval.eval_module choices F.Initial 1[::NutCoreModel.lo_module_0]0%num[::][::](head(C.zero_sample NutCoreModel.lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->S.execution choices initial(Prefix.samples inputs)before records ->
 G.flow choices initial(Prefix.samples inputs)before entry last_entry origins items sources owners ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 Eval.eval_module choices(F.Cycle(P.cycle choices after))1[::NutCoreModel.lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 E.retire_owner choices before=Some owner ->E.actual_receipt choices before owner=Some receipt ->
 owners owner=Some(J.capture_id retired,J.capture_store retired) ->
 low 39(Store.acc 7919%num(A.lane_store(P.actual choices before)))=J.cell_pc retired ->
 is_zero(Store.acc 46584%num(A.lane_store(P.actual choices before)))=true ->
 IMPCJointSchema.IMPCJointSchema.cells_from(R.instance choices initial(Prefix.samples inputs)before)expected[::retired]oldcursor debts ->
 SL.chain choices initial(Prefix.samples inputs)before[::retired]oldcursor debts ->
 IMFetchActivePendingHistory.IMFetchActivePendingHistory.history choices initial(Prefix.samples inputs)before cache relay q seed pending0 ->
 Plain.plain_cursor claim ->J.cursor_realized choices before q pending0 claim ->low 39 oldcursor=J.next_cf_pc claim ->
 IMPCJointSchema.IMPCJointSchema.cells_from(X.instance choices initial(Prefix.samples inputs)before)(E.retired_successor receipt)[::]oldcursor debts.
Proof.
 move=>Init Domain Run Flow Link EvalAfter Retire Receipt Source PC NoRedirect Chain Ledger History Kind Realized Cursor.
 have Result:=IMPCSuccessorRetirement.IMPCSuccessorRetirement.actual_remove_here choices inputs initial before after records entry last_entry origins items sources owners expected retired[::]oldcursor debts owner receipt Init Domain Run Flow Link EvalAfter Retire Receipt Source PC NoRedirect Chain Ledger.
 destruct Result as[New|[Jalr[OddPrediction[Saved[ActualLedger Unequal]]]]].
 - exact(IMPCReceiptLedgerLift.IMPCReceiptLedgerLift.chain_lift _ _ _ _ _ _ _ _ New).
 - have RawOdd:lsb(E.retired_saved_target receipt)=true by rewrite Saved.
   have Explained:=Odd.actual_pending_explanations choices inputs initial before after records entry last_entry origins items sources owners owner receipt retired oldcursor debts Init Domain Run Flow Link EvalAfter Source Retire Receipt Jalr NoRedirect RawOdd ActualLedger.
   exact(pending_plain_chain choices _ initial(Prefix.samples inputs)before records(E.retired_successor receipt)oldcursor debts cache relay q seed pending0 claim Init(proj1 Domain)Run History Kind Realized Cursor Explained).
Qed.
Theorem actual_remove_here choices inputs initial before after records entry last_entry origins items sources owners expected retired rest oldcursor debts owner receipt cache relay q seed pending0 claim:
 Eval.eval_module choices F.Initial 1[::NutCoreModel.lo_module_0]0%num[::][::](head(C.zero_sample NutCoreModel.lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->S.execution choices initial(Prefix.samples inputs)before records ->
 G.flow choices initial(Prefix.samples inputs)before entry last_entry origins items sources owners ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 Eval.eval_module choices(F.Cycle(P.cycle choices after))1[::NutCoreModel.lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 E.retire_owner choices before=Some owner ->E.actual_receipt choices before owner=Some receipt ->
 owners owner=Some(J.capture_id retired,J.capture_store retired) ->
 low 39(Store.acc 7919%num(A.lane_store(P.actual choices before)))=J.cell_pc retired ->
 is_zero(Store.acc 46584%num(A.lane_store(P.actual choices before)))=true ->
 IMPCJointSchema.IMPCJointSchema.cells_from(R.instance choices initial(Prefix.samples inputs)before)expected(retired::rest)oldcursor debts ->
 SL.chain choices initial(Prefix.samples inputs)before(retired::rest)oldcursor debts ->
 IMFetchActivePendingHistory.IMFetchActivePendingHistory.history choices initial(Prefix.samples inputs)before cache relay q seed pending0 ->
 Plain.plain_cursor claim ->J.cursor_realized choices before q pending0 claim ->low 39 oldcursor=J.next_cf_pc claim ->
 IMPCJointSchema.IMPCJointSchema.cells_from(X.instance choices initial(Prefix.samples inputs)before)(E.retired_successor receipt)rest oldcursor debts.
Proof.
 move=>Init Domain Run Flow Link EvalAfter Retire Receipt Source PC NoRedirect Chain Ledger History Kind Realized Cursor.
 destruct rest as[|child tail].
 - exact(actual_empty_remove choices inputs initial before after records entry last_entry origins items sources owners expected retired oldcursor debts owner receipt cache relay q seed pending0 claim Init Domain Run Flow Link EvalAfter Retire Receipt Source PC NoRedirect Chain Ledger History Kind Realized Cursor).
 - exact(Odd.actual_nonempty_remove_here choices inputs initial before after records entry last_entry origins items sources owners expected retired child tail oldcursor debts owner receipt Init Domain Run Flow Link EvalAfter Retire Receipt Source PC NoRedirect Chain Ledger).
Qed.
End IMPCPlainCursorRetirement.
