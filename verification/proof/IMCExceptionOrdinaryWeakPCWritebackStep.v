From NutProof Require IMCExceptionOrdinaryAUIPCJointActualRFStep IMCExceptionOrdinaryJumpJointActualRFStep IMCExceptionOrdinaryLink.

From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMWeakPCFrontier IMPCReferenceWriteFields IMPCArithmeticCapture IMStrictLinkedCheckerWindow RFPhasePlainZeroLocalStep PipelineResetCoherence.
Module IMCExceptionOrdinaryWeakPCWritebackStep.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
(* Only THIS actually selected PC-dependent nonzero-rd writeback needs the
   signed39 format of its reference current PC. Zero-rd consumes no PC data;
   dormant WB entries and entries killed by reset create no such premise. *)
Theorem actual_step op choices inputs initial before after records events owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 ledger_history choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before)events ->
 IMWeakPCFrontier.IMWeakPCFrontier.weak_joint(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before) ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)=Some owner ->
 is_zero(Store.acc(IMPCArithmeticCapture.IMPCArithmeticCapture.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false ->
 (Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))<>zeros 5 ->IMWeakPCFrontier.IMWeakPCFrontier.canonical39(Store.acc 14718%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))) ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)).
Proof.
 move=>Initialize Domain Past Link Evaluate Ledger Joint Slot Active Canonical Reset.
 have[checker[CheckerStore CheckerState]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after Link.
 have Cycle:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after Link.
 have Eval:=Evaluate. rewrite Cycle in Eval.
 have Selected:is_zero(Store.acc(IMPCArithmeticCapture.IMPCArithmeticCapture.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store checker))=false by rewrite CheckerStore.
 have[Valid[Low RD]]:=IMPCReferenceWriteFields.IMPCReferenceWriteFields.selected_fields checker op Selected.
 case Zero:(Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))==zeros 5).
 - have ZeroRD:extract 11 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store checker))=zeros 5.
   { rewrite -RD CheckerStore. exact(elimT eqP Zero). }
   have CheckReset:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store checker))=true by rewrite CheckerStore.
   have Result:=RFPhasePlainZeroLocalStep.RFPhasePlainZeroLocalStep.zero_step choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before)events Ledger(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)checker Eval Valid CheckReset Low ZeroRD(proj1 Joint).
   by rewrite CheckerState in Result.
 - have Nonzero:Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))<>zeros 5.
   { move=>Equal. rewrite Equal eqxx in Zero. discriminate Zero. }
   have BeforeSlot:EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before))=Some owner.
   { destruct Link. exact Slot. }
   have[_ ResetAlias]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before))(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before).
   change((if is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))then EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)else None)=Some owner)in BeforeSlot.
   rewrite ResetAlias in BeforeSlot.
   have BeforeClear:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true.
   { case Clear:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))in BeforeSlot;first by rewrite ?Clear. discriminate BeforeSlot. }
   have Format:IMWeakPCFrontier.IMWeakPCFrontier.canonical39(Store.acc 14718%num(ActualRegisterLane.ActualRegisterLane.lane_store checker)).
   { rewrite CheckerStore. exact(Canonical Nonzero). }
   have Strong:=IMWeakPCFrontier.IMWeakPCFrontier.upgrade_joint choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before))(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before).+1)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)checker(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)Joint BeforeClear Format.
   destruct op.
   + exact(IMCExceptionOrdinaryAUIPCJointActualRFStep.IMCExceptionOrdinaryAUIPCJointActualRFStep.actual_joint_rf_step choices inputs initial before after records events owner Initialize Domain Past Link Evaluate Ledger Strong Slot Active Reset).
   + exact(IMCExceptionOrdinaryJumpJointActualRFStep.IMCExceptionOrdinaryJumpJointActualRFStep.actual_joint_rf_step IMCExceptionOrdinaryJumpJointActualRFStep.IMCExceptionOrdinaryJumpJointActualRFStep.Direct choices inputs initial before after records events owner Initialize Domain Past Link Evaluate Ledger Strong Slot Active Reset).
   + exact(IMCExceptionOrdinaryJumpJointActualRFStep.IMCExceptionOrdinaryJumpJointActualRFStep.actual_joint_rf_step IMCExceptionOrdinaryJumpJointActualRFStep.IMCExceptionOrdinaryJumpJointActualRFStep.Indirect choices inputs initial before after records events owner Initialize Domain Past Link Evaluate Ledger Strong Slot Active Reset).
Qed.
End IMCExceptionOrdinaryWeakPCWritebackStep.
