From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMWeakPCFrontier IMPCReferenceWriteFields IMPCArithmeticCapture IMAUIPCJointActualRFStep IMJumpJointActualRFStep IMStrictLinkedCheckerWindow RFPhasePlainZeroLocalStep PipelineResetCoherence.
Module IMWeakPCWritebackStep.
Module W:=IMWeakPCFrontier.IMWeakPCFrontier.
Module Fields:=IMPCReferenceWriteFields.IMPCReferenceWriteFields.
Module I:=IMPCArithmeticCapture.IMPCArithmeticCapture.
Module U:=IMAUIPCJointActualRFStep.IMAUIPCJointActualRFStep.
Module Jump:=IMJumpJointActualRFStep.IMJumpJointActualRFStep.
Module Window:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module RF:=RFPhaseCorrespondence.RFPhaseCorrespondence.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
(* Only THIS actually selected PC-dependent nonzero-rd writeback needs the
   signed39 format of its reference current PC. Zero-rd consumes no PC data;
   dormant WB entries and entries killed by reset create no such premise. *)
Theorem actual_step op choices inputs initial before after records events owner:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 ledger_history choices(P.cycle choices before)(P.states choices before)(P.tokens choices before)(P.stores choices before)events ->
 W.weak_joint(P.actual choices before)(P.tokens choices before) ->T.checker_token(P.tokens choices after)=Some owner ->
 is_zero(Store.acc(I.guard op)(A.lane_store(P.actual choices after)))=false ->
 (Store.acc 15936%num(A.lane_store(P.actual choices after))<>zeros 5 ->W.canonical39(Store.acc 14718%num(A.lane_store(P.actual choices after)))) ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))=true ->RF.state_relation(V.view_state(P.actual choices after)).
Proof.
 move=>Initialize Domain Past Link Evaluate Ledger Joint Slot Active Canonical Reset.
 have[checker[CheckerStore CheckerState]]:=Window.next_view choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after Link.
 have Cycle:=PF.link_cycle Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after Link.
 have Eval:=Evaluate. rewrite Cycle in Eval.
 have Selected:is_zero(Store.acc(I.guard op)(A.lane_store checker))=false by rewrite CheckerStore.
 have[Valid[Low RD]]:=Fields.selected_fields checker op Selected.
 case Zero:(Store.acc 15936%num(A.lane_store(P.actual choices after))==zeros 5).
 - have ZeroRD:extract 11 7(Store.acc 9773%num(A.lane_store checker))=zeros 5.
   { rewrite -RD CheckerStore. exact(elimT eqP Zero). }
   have CheckReset:is_zero(Store.acc 1297%num(A.lane_store checker))=true by rewrite CheckerStore.
   have Result:=RFPhasePlainZeroLocalStep.RFPhasePlainZeroLocalStep.zero_step choices(P.cycle choices before)(P.previous choices before)(P.inputs choices before)(P.states choices before)(P.inputs choices after)(P.states choices after)(P.tokens choices before)(P.stores choices before)events Ledger(P.actual choices before)checker Eval Valid CheckReset Low ZeroRD(proj1 Joint).
   by rewrite CheckerState in Result.
 - have Nonzero:Store.acc 15936%num(A.lane_store(P.actual choices after))<>zeros 5.
   { move=>Equal. rewrite Equal eqxx in Zero. discriminate Zero. }
   have BeforeSlot:T.checker_token(T.advance_tokens(P.cycle choices before)(A.lane_store(P.actual choices before))(P.tokens choices before))=Some owner.
   { destruct Link. exact Slot. }
   have[_ ResetAlias]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(F.Cycle(P.cycle choices before))(P.previous choices before)(P.inputs choices before)(P.states choices before)(P.actual choices before).
   change((if is_zero(Store.acc 7922%num(A.lane_store(P.actual choices before)))then T.wb_token(P.tokens choices before)else None)=Some owner)in BeforeSlot.
   rewrite ResetAlias in BeforeSlot.
   have BeforeClear:is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true.
   { case Clear:(is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before))))in BeforeSlot;first by rewrite ?Clear. discriminate BeforeSlot. }
   have Format:W.canonical39(Store.acc 14718%num(A.lane_store checker)).
   { rewrite CheckerStore. exact(Canonical Nonzero). }
   have Strong:=W.upgrade_joint choices(F.Cycle(P.cycle choices before))(F.Cycle(P.cycle choices before).+1)(P.previous choices before)(P.inputs choices before)(P.states choices before)(P.inputs choices after)(P.states choices after)(P.actual choices before)checker(P.tokens choices before)Joint BeforeClear Format.
   destruct op.
   + exact(U.actual_joint_rf_step choices inputs initial before after records events owner Initialize Domain Past Link Evaluate Ledger Strong Slot Active Reset).
   + exact(Jump.actual_joint_rf_step Jump.Direct choices inputs initial before after records events owner Initialize Domain Past Link Evaluate Ledger Strong Slot Active Reset).
   + exact(Jump.actual_joint_rf_step Jump.Indirect choices inputs initial before after records events owner Initialize Domain Past Link Evaluate Ledger Strong Slot Active Reset).
Qed.
Print Assumptions actual_step.
End IMWeakPCWritebackStep.
