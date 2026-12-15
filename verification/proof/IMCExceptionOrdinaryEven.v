From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMBRUNoRedirectCapturePrediction IMStrictLinkedCheckerWindow.
From NutProof Require IMCExceptionOrdinaryCSR IMCExceptionOrdinaryMOU IMCExceptionEventDelay IMCExceptionCursorLedger.
From NutProof Require IMCNonBRUEXRedirectClear IMCCompressedRedirectExclusion IMCPCReceiptCheckerFields FrontendIMCLegalOwnerExecution IMCCompressedWordView IMCPCSuccessorShapes IMNonBRURedirectTarget.
Module IMCExceptionOrdinaryEven.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma compressed_masks:all(fun row=>(low 2(RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern row))==ones 2)&&
 (low 2(RVCInstructionPatterns.RVCInstructionPatterns.literal(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern row))!=ones 2))FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.c_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma c_not_ordinary code:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.c_word code ->low 2 code!=ones 2.
Proof.
 move=>[row[Member[Guard Legal]]]. move/andP:Guard=>[/eqP Match _].
 have/andP[/eqP Mask Non]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ compressed_masks Member.
 have Low:=f_equal(low 2)Match.
 rewrite (low_low _(Logic.eq_refl true:2<=64)) (DecoderMaskProjection.DecoderMaskProjection.low_mask_ones 2 _ _ Mask) !(low_low _(Logic.eq_refl true:2<=32)) (low_low _(Logic.eq_refl true:2<=16))in Low.
 by rewrite -Low.
Qed.
Theorem actual_nonbru choices inputs initial before records owner receipt:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 IMCExceptionCursorLedger.IMCExceptionCursorLedger.wb_event before=false ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=Some owner ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt ->
 Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::true] ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=false ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt=low 39(Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))).
Proof.
 move=>Init Domain Startup Delayed Past Retire Receipt Redirect NonBRU.
 have WB:EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)=Some owner.
 { unfold IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner in Retire. case Reset:(is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))in Retire;last discriminate Retire. exact Retire. }
 destruct Past as[reset_inputs edgeinputs states view Init0 Eval0 Prefix0 Trace0|current before records Past First EvalMiddle];first discriminate WB.
 have Gate:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))&&is_zero(Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))&& ~~is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true.
 { have WB0:=WB. rewrite(IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.wb_tokens choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current before First)in WB0.
   case Enabled:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))&&is_zero(Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))&& ~~is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))))in WB0 |- *;[reflexivity|discriminate WB0]. }
 have Slot:EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner.
 { rewrite(IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.wb_tokens choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current before First)Gate in WB. exact WB. }
 move/andP:Gate=>[/andP[Core Flush]Consume]. move/negbTE:Consume=>Consume.
 have ExOrigin:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.actual_origin choices inputs initial current records Past.
 have[issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)ExOrigin owner Slot.
 have ExTokens:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)ExOrigin.
 have[last0[_[Age _]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)ExTokens.
 have Older:Nat.lt owner(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)by rewrite Slot in Age;exact Age.
 have CurrentAt:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before owner=Some issue.
 { rewrite(EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_preserves_older_issue MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current before owner First Older). exact At. }
 have[receiptissue[ReceiptAt[_[_[Code[PC Saved]]]]]]:=IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.receipt_from_owner choices before owner receipt Receipt.
 rewrite CurrentAt in ReceiptAt. inversion ReceiptAt;subst receiptissue.
 have IssueNon:IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 8378%num issue)=false by rewrite -Code.
 have Sources:=IMBRUNoRedirectCapturePrediction.IMBRUNoRedirectCapturePrediction.actual_sources choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records Past.
 have Recorded:=FrontendIMCLegalOwnerExecution.FrontendIMCLegalOwnerExecution.recorded_from_frontend choices _ initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)Init Domain ExOrigin Sources.
 have Allowed:=Recorded owner issue At.
 have[wv[WM State]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current before First.
 have OrdinaryWB: ~~is_zero(Store.acc 41924%num(ActualRegisterLane.ActualRegisterLane.lane_store wv))=false by rewrite WM.
 have [Trap _]:=IMCExceptionEventDelay.IMCExceptionEventDelay.wb_normal (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current) wv Core OrdinaryWB.
 have CSR:=IMCExceptionOrdinaryCSR.IMCExceptionOrdinaryCSR.actual_clear choices inputs initial current records Startup Init Domain Trap Past Core.
 case Ordinary:(IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.ordinary(Store.acc 8378%num issue)).
 - have IM:FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 8378%num issue).
   { destruct Allowed as[IM|C];first exact IM. have Low:=c_not_ordinary _ C. change((low 2(Store.acc 8378%num issue)==ones 2)=true)in Ordinary. rewrite Ordinary in Low. discriminate Low. }
   have OldNon:IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_bru(Store.acc 8378%num issue)=false.
   { move:IssueNon. by rewrite/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_branch/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jal/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jalr Ordinary. }
   have[_ ALU]:=IMCNonBRUEXRedirectClear.IMCNonBRUEXRedirectClear.actual_ordinary_function choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)ExOrigin(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)owner issue(ActualFlatEdgeView.ActualFlatEdgeView.view_root(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))Slot At IM OldNon.
   have Target:=IMNonBRURedirectTarget.IMNonBRURedirectTarget.actual_nonbru_target choices _ _ _ _ _ _ _(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)wv Consume ltac:(by rewrite WM)CSR ALU.
   rewrite WM in Target.
   rewrite(IMCPCReceiptCheckerFields.IMCPCReceiptCheckerFields.successor_formula choices before owner receipt Receipt)
     (IMCPCSuccessorShapes.IMCPCSuccessorShapes.nonbru_successor _ _ _ NonBRU) PC Code /IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.instruction_increment Ordinary Target.
   by rewrite(low_low _(leqnn 39)).
 - have Compressed:low 2(Store.acc 8378%num issue)!=ones 2 by rewrite/IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.ordinary in Ordinary;exact(negbT Ordinary).
   have CWord:=IMCCompressedWordView.IMCCompressedWordView.actual_compressed _ Allowed Compressed.
   have[_ ALU]:=IMCNonBRUEXRedirectClear.IMCNonBRUEXRedirectClear.actual_function choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)ExOrigin(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)owner issue(ActualFlatEdgeView.ActualFlatEdgeView.view_root(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))Slot At CWord Compressed IssueNon.
   have Trace:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.actual_trace choices inputs initial current records Past.
   have FlushEX:is_zero(Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true by rewrite(proj1(MscratchPhaseControl.MscratchPhaseControl.csr_flush_equal_and_width(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))).
   have MOU:=IMCExceptionOrdinaryMOU.IMCExceptionOrdinaryMOU.normal_clear MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)owner issue Init Domain Trace Slot At Core FlushEX Trap Compressed.
   exfalso. exact(IMCCompressedRedirectExclusion.IMCCompressedRedirectExclusion.impossible choices _ _ _ _ _ _ _(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)wv Consume ltac:(by rewrite WM)MOU CSR ALU).
Qed.
Theorem actual_even choices inputs initial before records owner receipt:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 IMCExceptionCursorLedger.IMCExceptionCursorLedger.wb_event before=false ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=Some owner ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt ->
 Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::true] ->
 lsb(low 39(Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))=false ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt=low 39(Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))).
Proof.
 move=>Init Domain Startup Delayed Past Retire Receipt Redirect Even.
 case Bru:(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt));last exact(actual_nonbru choices inputs initial before records owner receipt Init Domain Startup Delayed Past Retire Receipt Redirect Bru).
 have[issue[At[_[_[Code[PC Saved]]]]]]:=IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.receipt_from_owner choices before owner receipt Receipt.
 rewrite(IMCPCReceiptCheckerFields.IMCPCReceiptCheckerFields.successor_formula choices before owner receipt Receipt).
 move/orP:Bru=>[/orP[Branch|Jal]|Jalr].
 - by rewrite(IMCPCSuccessorShapes.IMCPCSuccessorShapes.branch_successor _ _ _ Branch)Saved.
 - by rewrite(IMCPCSuccessorShapes.IMCPCSuccessorShapes.jal_successor _ _ _ Jal)Saved.
 - rewrite(IMCPCSuccessorShapes.IMCPCSuccessorShapes.jalr_successor _ _ _ Jalr)Saved.
   unfold IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.clear_target_bit0. move:Even.
   have Width:=size_low 39(Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))).
   destruct(low 39(Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))as[|bit tail];first discriminate Width.
   cbn. move=>Equal. by rewrite Equal.
Qed.
End IMCExceptionOrdinaryEven.
