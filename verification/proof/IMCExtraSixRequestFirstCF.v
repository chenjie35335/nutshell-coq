From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCFetchConsumedRequestNextInput IMCExtraSixInputQuiet IMCFrontendSegmentFacts IMCExtraSixCompressedFirstConsumer IBFExtraWaitingPCSources IBFExtraEffectiveOffset IBFOffsetSixValidByLength IBFHalfwordPCContract.
Module IMCExtraSixRequestFirstCF.














Definition crossing_pc choices(before:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):bits:=LoCircuit.LoCircuit.fit(Fuint 39)
 (cat(from_nat 3 6)(extract 38 3(Store.acc 46564%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))).
Lemma hot_controls{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store view)=false ->
 Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 is_zero(Store.acc 1343%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\is_zero(Store.acc 46571%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Input Clear. have[CacheReset Redirect]:=IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel_false _ Clear.
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46570%num 46569%num 1
 ltac:(eapply DUTIBFControlFields.DUTIBFControlFields.connection_pending;cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)
 ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have Width:size(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[b Word]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.width_one_bit _ Width.
 have InputWord:Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { rewrite Word in Input. destruct b;[exact Word|discriminate Input]. }
 have[_[_ Mask]]:=FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes view. rewrite Redirect in Mask.
 have Reset1343:is_zero(Store.acc 1343%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite(NutProof.FetchResetAliases.FetchResetAliases.shared_reset view)-(NutProof.FetchResetAliases.FetchResetAliases.cache_reset_equal view).
 have ResetIBF:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero view 46571%num 1343%num ltac:(apply IMCCaptureControlFacts.IMCCaptureControlFacts.reset_pending;cbn[IMCCaptureControlFacts.IMCCaptureControlFacts.reset_statements List.In];tauto)Reset1343.
 exact(conj InputWord(conj Mask(conj Reset1343 ResetIBF))).
Qed.



Definition extra_pending choices(current pivot:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Prop:=
 pivot=current /\Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 2 1 /\
 Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 3 6 /\
 Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::true] /\
 ~IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)) /\~CFNoCaptureControlFacts.CFNoCaptureControlFacts.canceled(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
Definition pending choices(current pivot:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Prop:=IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.pending choices current pivot \/extra_pending choices current pivot.
Lemma ordinary_no_capture choices initial whole current records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 2 1 ->
 Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 3 6 ->
 Store.acc 51324%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::false] ->
 Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::true] ->
 Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::false] ->
 is_zero(Store.acc 1343%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 is_zero(Store.acc 47254%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 is_zero(Store.acc 47215%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true.
Proof.
 move=>Run State Offset Ordinary Input Mask Reset Flush.
 have Effective:=IBFExtraEffectiveOffset.IBFExtraEffectiveOffset.effective_six(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)State Offset.
 have Valid:=IBFOffsetSixValidByLength.IBFOffsetSixValidByLength.actual_valid(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)true false State Effective Ordinary Mask.
 rewrite Input /= in Valid.
 case Grab:(is_zero(Store.acc 47215%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))));first reflexivity.
 have Cap:IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)):=conj Reset(conj Flush Grab).
 have[Out _]:=IMCCaptureControlFacts.IMCCaptureControlFacts.actual_capture choices initial whole current records Run Cap.
 rewrite Valid in Out. discriminate Out.
Qed.
Theorem actual_consumer choices reset_sample initial whole before after current records cache relay q seed pending0:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole before cache relay q seed pending0 ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment choices initial whole after current ->
 is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=false ->
 Store.acc 46318%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::true] ->
 Store.acc 46399%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::false] ->
 Store.acc 46316%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::false] ->
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=from_nat 2 1 ->
 Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=from_nat 3 6 ->
 exists inputpivot cache1 relay1 q1 pending1,
 IMCFetchNextInputSpan.IMCFetchNextInputSpan.quiet choices initial whole after inputpivot /\IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment choices initial whole inputpivot current /\
 IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole inputpivot cache1 relay1 q1 seed pending1 /\
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices inputpivot))=from_nat 2 1 /\
 Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices inputpivot))=from_nat 3 6 /\
 (IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices inputpivot))=true \/
 (inputpivot=current /\is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices inputpivot)))=true) \/
 exists cfpivot,IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.quiet choices initial whole inputpivot cfpivot /\IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment choices initial whole cfpivot current /\
 (CFNoCaptureControlFacts.CFNoCaptureControlFacts.canceled(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices cfpivot)) \/
 (IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices cfpivot)) /\Store.acc 51299%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices cfpivot))=crossing_pc choices before) \/
 pending choices current cfpivot)).
Proof.
 move=>Init Domain Run Trace Link Path Input Ready ResetClear FlushClear State Offset.
 have Found:=IMCFetchConsumedRequestNextInput.IMCFetchConsumedRequestNextInput.actual_next_input choices reset_sample initial whole before after current records cache relay q seed pending0 Init Domain Run Trace Link Path Input Ready ResetClear FlushClear.
 destruct Found as(entry & rest & id & request & inputpivot & cache1 & relay1 & q1 & pending1 & Queue & Tag & InputQuiet & Suffix & PivotTrace & Event).
 have[State1 Offset1]:=IMCExtraSixInputQuiet.IMCExtraSixInputQuiet.actual_cursor_hold choices initial whole after inputpivot InputQuiet State Offset.
 exists inputpivot,cache1,relay1,q1,pending1. split;first exact InputQuiet. split;first exact Suffix. split;first exact PivotTrace. split;first exact State1. split;first exact Offset1.
 destruct Event as[Cancel|[[Valid PC]|[Same[NoInput Clear]]]].
 - by left.
 - case Cancel:(IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices inputpivot)));first by left.
   have[InputWord[Mask[Reset1343 ResetIBF]]]:=hot_controls(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices inputpivot)Valid Cancel.
   have CursorPC:LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices inputpivot)))=crossing_pc choices before.
   { rewrite(IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.extra_pc(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices inputpivot)State1 Mask)Offset1 PC/crossing_pc. reflexivity. }
   have CompWord:=IBFHalfwordPCContract.IBFHalfwordPCContract.actual_compressed(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices inputpivot).
   case Comp:(IBFHalfwordPCContract.IBFHalfwordPCContract.compressed(Store.acc 51300%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices inputpivot))))in CompWord.
   + right;right.
     have[cfpivot[QuietCF[Rest EventCF]]]:=IMCExtraSixCompressedFirstConsumer.IMCExtraSixCompressedFirstConsumer.actual_consumer choices initial whole inputpivot current Suffix State1 Offset1 CompWord InputWord Mask.
     exists cfpivot. split;first exact QuietCF. split;first exact Rest.
     destruct EventCF as[Canceled|[[Capture Saved]|Pending]].
     * by left.
     * right;left. split;first exact Capture. by rewrite CursorPC in Saved.
     * right;right;right. destruct Pending as[Same[[ST[OFF[Cbit IV]]][NC NR]]].
       exact(conj Same(conj ST(conj OFF(conj IV(conj NC NR))))).
   + have[CacheReset Redirect]:=IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel_false _ Cancel.
     have[_[Front _]]:=FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices inputpivot).
     have Flush:is_zero(Store.acc 47254%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices inputpivot)))=true by rewrite Front Redirect.
     have First:=IMCFrontendSegmentFacts.IMCFrontendSegmentFacts.first_edge_eval choices initial whole inputpivot current Suffix.
     destruct First as[Same|[waitingfirst[pivot_records[PivotRun[NextLink[Eval Tail]]]]]].
     * right;right. exists inputpivot. split;first exact(IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.same choices initial whole inputpivot). split;first exact Suffix.
       right;right;right.
       have[pivot_records PivotRun]:=IMCFrontendSegmentFacts.IMCFrontendSegmentFacts.execution _ _ _ _ _ Suffix.
       rewrite -Same in PivotRun.
       have NoCF:=ordinary_no_capture choices initial whole inputpivot pivot_records PivotRun State1 Offset1 CompWord InputWord Mask Reset1343 Flush.
       split;first exact Same. rewrite -Same. split;first exact State1. split;first exact Offset1. split;first exact InputWord. split.
       -- move=>[_[_ Grab]]. by rewrite NoCF in Grab.
       -- move=>[Bad|Bad];[rewrite Reset1343 in Bad|rewrite Flush in Bad];discriminate Bad.
     * right;right.
       have NoCF:=ordinary_no_capture choices initial whole inputpivot pivot_records PivotRun State1 Offset1 CompWord InputWord Mask Reset1343 Flush.
       have One:=IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.advance choices initial whole inputpivot inputpivot waitingfirst pivot_records(IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.same choices initial whole inputpivot)PivotRun NextLink Eval Reset1343 Flush NoCF.
       have[cfpivot[WaitQuiet[Rest Consumer]]]:=IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.extra_cursor_consumer choices initial whole inputpivot waitingfirst current NextLink State1 Offset1 CompWord InputWord Mask ResetIBF Tail.
       exists cfpivot. split;first exact(IMCFrontendSegmentFacts.IMCFrontendSegmentFacts.quiet_trans _ _ _ _ _ _ One WaitQuiet). split;first exact Rest.
       destruct Consumer as[Canceled|[[Capture Saved]|Pending]].
       -- by left.
       -- right;left. split;first exact Capture. by rewrite CursorPC in Saved.
       -- right;right;left. exact Pending.
 - right;left. exact(conj Same NoInput).
Qed.
End IMCExtraSixRequestFirstCF.
Print Assumptions IMCExtraSixRequestFirstCF.actual_consumer.
