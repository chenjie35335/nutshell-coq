From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCJointInvariantDraft IMBRUNoRedirectSelectedRaw IMBRUNoRedirectSelected IMPCReceiptCheckerFields IMPCReceiptBranchSelection IMStrictLinkedCheckerWindow EXTokenHistoryValidity IMBRUNoRedirectCapturePrediction IMNoExceptionSelectedPCEXFU JALRecordedFunctionModes JALRRecordedFunctionModes EXNormalALUValid IMPCReceiptJumpSelection IMNoExceptionSelectedBranchFU BranchThreeViewFunction BranchThreeViewInstruction. 
Module IMBRUCurrentReceiptNoRedirect.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module O:=IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module FU:=IMNoExceptionSelectedPCEXFU.IMNoExceptionSelectedPCEXFU.
Module I:=IMPCArithmeticCapture.IMPCArithmeticCapture.
Module Select:=IMPCReceiptJumpSelection.IMPCReceiptJumpSelection.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Module Bridge:=IMBRUNoRedirectCapturePrediction.IMBRUNoRedirectCapturePrediction.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module W:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.
Module Selected:=IMBRUNoRedirectSelectedRaw.IMBRUNoRedirectSelectedRaw.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module Pred:=IssuePredictionOwnerGhost.IssuePredictionOwnerGhost.
Module X:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module H:=EXFunctionHistory.EXFunctionHistory.
Theorem current_receipt_prediction choices inputs initial before after records entry last origins items sources owners owner receipt c:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->
 S.execution choices initial(Prefix.samples inputs)before records ->
 G.flow choices initial(Prefix.samples inputs)before entry last origins items sources owners ->
 owners owner=Some(J.capture_id c,J.capture_store c) ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 E.retire_owner choices before=Some owner ->E.actual_receipt choices before owner=Some receipt ->
 is_zero(Store.acc 46584%num(A.lane_store(P.actual choices before)))=true ->
 E.is_bru(E.retired_code receipt)=true ->
 E.retired_saved_target receipt=J.cell_prediction c.
Proof.
 move=>Init Domain Past Flow Owner Second EvalAfter Retire Receipt NoRedirect Bru.
 have WB:T.wb_token(P.tokens choices before)=Some owner.
 { unfold E.retire_owner in Retire. case Reset:(is_zero(Store.acc 7922%num(A.lane_store(P.actual choices before))))in Retire;last discriminate Retire. exact Retire. }
 destruct Past as[reset_inputs edgeinputs states view Init0 Eval0 Prefix0 Trace0|current before records Past First EvalMiddle];first discriminate WB.
 have Slot:T.ex_token(P.tokens choices current)=Some owner.
 { have WB0:=WB. rewrite(IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.wb_tokens choices initial(Prefix.samples inputs)current before First)in WB0.
   case Enabled:(is_zero(Store.acc 1297%num(A.lane_store(P.actual choices current)))&&is_zero(Store.acc 8320%num(A.lane_store(P.actual choices current)))&& ~~is_zero(Store.acc 8256%num(A.lane_store(P.actual choices current))))in WB0;last discriminate WB0. exact WB0. }
 have MiddlePast:=S.next choices initial(Prefix.samples inputs)current before records Past First EvalMiddle.
 have AfterPast:=S.next choices initial(Prefix.samples inputs)before after _ MiddlePast Second EvalAfter.
 have[Checker Code]:=IMPCReceiptCheckerFields.IMPCReceiptCheckerFields.actual_fields choices inputs initial before after _ owner receipt MiddlePast Second EvalAfter Retire Receipt.
 have Origin:=@O.actual_origin choices inputs initial before _ MiddlePast.
 have Tokens:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices(P.cycle choices before)(P.states choices before)(P.tokens choices before)(P.stores choices before)Origin.
 have[_[WBValid _]]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices(P.cycle choices before)(P.states choices before)(P.tokens choices before)Tokens _ (V.view_root(P.actual choices before)).
 have Active:T.active(A.lane_store(P.actual choices before))7921%num=true.
 { rewrite WB in WBValid. exact(Logic.eq_sym WBValid). }
 have NoRedirectWord:Store.acc 46584%num(A.lane_store(P.actual choices before))=[::false].
 { have Width:=FetchRedirectLiveWBOwner.FetchRedirectLiveWBOwner.field_type(P.actual choices before)46584%num(Fuint 1)ltac:(cbn[FetchRedirectLiveWBOwner.FetchRedirectLiveWBOwner.fields List.In];tauto).
   have[bit Bit]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit(P.actual choices before)46584%num 1324%num ltac:(apply FetchRedirectLiveWBOwner.FetchRedirectLiveWBOwner.pending;cbn[FetchRedirectLiveWBOwner.FetchRedirectLiveWBOwner.statements List.In];tauto)Width.
   rewrite Bit in NoRedirect. destruct bit;first discriminate NoRedirect. exact Bit. }
 have ExOrigin:=@O.actual_origin choices inputs initial current records Past.
 have[issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)ExOrigin owner Slot.
 have ExTokens:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)ExOrigin.
 have[last0[_[Age _]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)ExTokens.
 have Older:Nat.lt owner(P.cycle choices current)by rewrite Slot in Age;exact Age.
 have CurrentAt:P.stores choices before owner=Some issue.
 { rewrite(PF.link_preserves_older_issue Q.LoadQueue choices initial(Prefix.samples inputs)current before owner First Older). exact At. }
 have[id[capture[Source[Event[PC[Prediction Branch]]]]]]:=G.owner_source _ _ _ _ _ _ _ _ _ _ Flow owner issue CurrentAt.
 rewrite Owner in Source. inversion Source;subst id capture.
 have ExPrediction:=Pred.same_owner_ex choices(P.cycle choices current)(P.previous choices current)(P.inputs choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)owner issue(P.actual choices current)ExOrigin Slot At.
 have Predict:low 39(Store.acc 7674%num(A.lane_store(P.actual choices current)))=J.cell_prediction c.
 { rewrite ExPrediction /Pred.predicted At /H.field_value Prediction X.fit_idempotent X.fit_uint_low(low_low _(leqnn 39)). reflexivity. }
 have[wv[rv[WM RM]]]:=W.two_views choices initial(Prefix.samples inputs)current before after First Second.
 have C1:=PF.link_cycle Q.LoadQueue choices initial(Prefix.samples inputs)current before First.
 have C2:=PF.link_cycle Q.LoadQueue choices initial(Prefix.samples inputs)before after Second.
 have E1:R.eval_module choices(F.Cycle(P.cycle choices current).+1)1[::lo_module_0]0%num[::](P.states choices current)(P.inputs choices before)false=Some(P.states choices before).
 { rewrite -C1. exact EvalMiddle. }
 have E2:R.eval_module choices(F.Cycle(P.cycle choices current).+2)1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after).
 { rewrite -C1 -C2. exact EvalAfter. }
 have[receiptissue[_[_[_[_[_ Saved]]]]]]:=E.receipt_from_owner _ _ _ _ Receipt.
 rewrite Saved -Predict.
 have Jump:forall direct,Select.flag direct(E.retired_code receipt)=true ->Store.acc 46586%num(A.lane_store(P.actual choices before))=low 39(Store.acc 7674%num(A.lane_store(P.actual choices current))).
 { move=>direct Kind.
   have Flag:Select.flag direct(Store.acc 9773%num(A.lane_store(P.actual choices after)))=true.
   { rewrite Code. unfold Select.flag in Kind|-*. destruct direct;unfold E.is_jal,E.is_jalr,E.opcode in Kind|-*;by rewrite(low_low _(erefl true:7<=32)). }
   have Chosen:=Select.actual_selected choices inputs initial after _ direct Init Domain AfterPast Checker Flag.
   have Result:=Selected.jump_three_views choices inputs initial current records owner(P.inputs choices before)(P.states choices before)(P.inputs choices after)(P.states choices after)direct wv rv Init Domain Past Slot ltac:(rewrite WM;exact Active)ltac:(rewrite WM;exact NoRedirectWord)ltac:(rewrite RM;exact Checker)ltac:(rewrite RM;exact Chosen).
   rewrite WM in Result. exact Result. }
 move/orP:Bru=>[/orP[BranchFlag|Jal]|Jalr];[|exact(Jump true Jal)|exact(Jump false Jalr)].
 have Flag:E.is_branch(Store.acc 9773%num(A.lane_store(P.actual choices after)))=true.
 { rewrite Code /E.is_branch /E.opcode(low_low _(erefl true:7<=32)). exact BranchFlag. }
 have[n[Bound Chosen]]:=IMPCReceiptBranchSelection.IMPCReceiptBranchSelection.actual_selected choices inputs initial after _ Init Domain AfterPast Checker Flag.
 have Result:=Selected.branch_three_views choices inputs initial current records owner(P.inputs choices before)(P.states choices before)(P.inputs choices after)(P.states choices after)n wv rv Init Domain Past Slot ltac:(rewrite WM;exact Active)ltac:(rewrite WM;exact NoRedirectWord)ltac:(rewrite RM;exact Checker)E1 E2 Bound ltac:(rewrite RM;exact Chosen).
 rewrite WM in Result. exact Result.
Qed.
End IMBRUCurrentReceiptNoRedirect.
