From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMFetchConsumedRequestNextInput IMExtraSixInputQuiet IMExtraSixOrdinary IMFetchLatestEpochResponse IBFExtraWaitingPCSources.
Module IMExtraSixRequestFirstCF.
Module Next:=IMFetchConsumedRequestNextInput.IMFetchConsumedRequestNextInput.
Module Quiet:=IMExtraSixInputQuiet.IMExtraSixInputQuiet.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module C:=IMFetchActivePendingStep.IMFetchActivePendingStep.
Module W:=IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.
Module F:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
Module Reset:=FetchResetAliases.FetchResetAliases.
Module B:=DUTIBFControlFields.DUTIBFControlFields.
Module Fit:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition crossing_pc choices(before:P.point choices):bits:=LoCircuit.LoCircuit.fit(Fuint 39)
 (cat(from_nat 3 6)(extract 38 3(Store.acc 46564%num(A.lane_store(P.actual choices before))))).
Lemma hot_controls{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 is_zero(Store.acc 46570%num(A.lane_store view))=false ->C.cancel(A.lane_store view)=false ->
 Store.acc 46570%num(A.lane_store view)=[::true] /\Store.acc 46488%num(A.lane_store view)=[::false] /\
 is_zero(Store.acc 1343%num(A.lane_store view))=true /\is_zero(Store.acc 46571%num(A.lane_store view))=true.
Proof.
 move=>Input Clear. have[CacheReset Redirect]:=C.cancel_false _ Clear.
 have Alias:=A.lane_reference_connection view 46570%num 46569%num 1
 ltac:(eapply B.connection_pending;cbn[B.connections List.In];tauto)
 ltac:(apply B.field_type;cbn[B.typed_fields List.In];tauto).
 have Width:size(Store.acc 46570%num(A.lane_store view))= 1 by rewrite Alias Fit.fit_uint_low size_low.
 have[b Word]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.width_one_bit _ Width.
 have InputWord:Store.acc 46570%num(A.lane_store view)=[::true].
 { rewrite Word in Input. destruct b;[exact Word|discriminate Input]. }
 have[_[_ Mask]]:=FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes view. rewrite Redirect in Mask.
 have Reset1343:is_zero(Store.acc 1343%num(A.lane_store view))=true by rewrite(Reset.shared_reset view)-(Reset.cache_reset_equal view).
 have ResetIBF:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero view 46571%num 1343%num ltac:(apply F.reset_pending;cbn[F.reset_statements List.In];tauto)Reset1343.
 exact(conj InputWord(conj Mask(conj Reset1343 ResetIBF))).
Qed.
Theorem actual_consumer choices reset_sample initial whole before after current records cache relay q seed pending:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole before records ->H.history choices initial whole before cache relay q seed pending ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 W.segment choices initial whole after current ->
 is_zero(Store.acc 46570%num(A.lane_store(P.actual choices before)))=false ->
 Store.acc 46318%num(A.lane_store(P.actual choices before))=[::true] ->
 Store.acc 46399%num(A.lane_store(P.actual choices before))=[::false] ->
 Store.acc 46316%num(A.lane_store(P.actual choices before))=[::false] ->
 Store.acc 51294%num(A.lane_store(P.actual choices after))=from_nat 2 1 ->
 Store.acc 51292%num(A.lane_store(P.actual choices after))=from_nat 3 6 ->
 exists inputpivot,
 IMFetchNextInputSpan.IMFetchNextInputSpan.quiet choices initial whole after inputpivot /\W.segment choices initial whole inputpivot current /\
 Store.acc 51294%num(A.lane_store(P.actual choices inputpivot))=from_nat 2 1 /\
 Store.acc 51292%num(A.lane_store(P.actual choices inputpivot))=from_nat 3 6 /\
 (C.cancel(A.lane_store(P.actual choices inputpivot))=true \/
 (inputpivot=current /\is_zero(Store.acc 46570%num(A.lane_store(P.actual choices inputpivot)))=true) \/
 (inputpivot=current /\is_zero(Store.acc 46570%num(A.lane_store(P.actual choices inputpivot)))=false) \/
 exists waitingfirst cfpivot,
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole inputpivot waitingfirst /\
 W.quiet choices initial whole waitingfirst cfpivot /\W.segment choices initial whole cfpivot current /\
 (CFNoCaptureControlFacts.CFNoCaptureControlFacts.canceled(A.lane_store(P.actual choices cfpivot)) \/
 (F.capturing(A.lane_store(P.actual choices cfpivot)) /\Store.acc 51299%num(A.lane_store(P.actual choices cfpivot))=crossing_pc choices before) \/
 W.pending choices current cfpivot)).
Proof.
 move=>Init Domain Run Trace Link Path Input Ready ResetClear FlushClear State Offset.
 have Found:=Next.actual_next_input choices reset_sample initial whole before after current records cache relay q seed pending Init Domain Run Trace Link Path Input Ready ResetClear FlushClear.
 destruct Found as(entry & rest & id & request & inputpivot & cache1 & relay1 & q1 & pending1 & Queue & Tag & InputQuiet & Suffix & PivotTrace & Event).
 have[State1 Offset1]:=Quiet.actual_cursor_hold choices initial whole after inputpivot InputQuiet State Offset.
 exists inputpivot. split;first exact InputQuiet. split;first exact Suffix. split;first exact State1. split;first exact Offset1.
 destruct Event as[Cancel|[[Valid PC]|[Same[NoInput Clear]]]].
 - by left.
 - case Cancel:(C.cancel(A.lane_store(P.actual choices inputpivot)));first by left.
   have First:=IMFetchLatestEpochResponse.IMFetchLatestEpochResponse.first_edge choices initial whole inputpivot current Suffix.
   destruct First as[Same|[waitingfirst[pivot_records[PivotRun[NextLink Tail]]]]].
   + right;right;left. exact(conj Same Valid).
   + right;right;right.
     have[InputWord[Mask[Reset1343 ResetIBF]]]:=hot_controls(P.actual choices inputpivot)Valid Cancel.
     have[Ordinary _]:=IMExtraSixOrdinary.IMExtraSixOrdinary.actual_ordinary choices initial whole inputpivot pivot_records PivotRun Domain State1 Offset1 InputWord Mask Reset1343.
     have CursorPC:LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num(A.lane_store(P.actual choices inputpivot)))=crossing_pc choices before.
     { rewrite(IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.extra_pc(P.actual choices inputpivot)State1 Mask)Offset1 PC/crossing_pc. reflexivity. }
     have[cfpivot[WaitQuiet[Rest Consumer]]]:=W.extra_cursor_consumer choices initial whole inputpivot waitingfirst current NextLink State1 Offset1 Ordinary InputWord Mask ResetIBF Tail.
     exists waitingfirst,cfpivot. split;first exact NextLink. split;first exact WaitQuiet. split;first exact Rest.
     destruct Consumer as[Canceled|[[Capture Saved]|Pending]].
     * by left.
     * right;left. split;first exact Capture. by rewrite CursorPC in Saved.
     * right;right. exact Pending.
 - right;left. exact(conj Same NoInput).
Qed.
Print Assumptions actual_consumer.
End IMExtraSixRequestFirstCF.
