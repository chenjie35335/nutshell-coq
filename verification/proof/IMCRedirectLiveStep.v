From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCJointInvariantDraft DecoderRedirectCancelStep FetchRedirectPipelineCancellation.
Module IMCRedirectLiveStep.






Theorem actual_step choices initial whole before after entry last origins items sources owners:
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole before entry last origins items sources owners ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::true] ->
 exists origins1 sources1 owners1,
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole after None last origins1[::]sources1 owners1 /\
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.live_origins choices after None[::]sources1 owners1=[::].
Proof.
 move=>Flow Link Eval Redirect.
 have Active:is_zero(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=false by rewrite Redirect.
 have[_ Decoder]:=FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.histories _ _ _ _ _ _ _ _ _(FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.decoder_flow _ _ _ _ _ _ _ _ _ _ Flow).
 have Canceled:=DecoderRedirectCancelStep.DecoderRedirectCancelStep.decoder_cancel choices initial whole before after origins items Decoder Link Eval Active.
 have[_ Empty]:=DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.flow_facts _ _ _ _ _ _ Canceled.
 have Next:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.step choices initial whole before after entry last origins items sources owners Flow Link Eval.
 rewrite(FetchRedirectCancellation.FetchRedirectCancellation.redirect_cancels_frontend(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)entry Active)
 (DecoderRedirectCancelStep.DecoderRedirectCancelStep.frontend_remember_redirect(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)entry last Active) -Empty in Next.
 have Slots:EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)=None /\EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)=None.
 { destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Known].
   exact(FetchRedirectPipelineCancellation.FetchRedirectPipelineCancellation.next_slots_empty v0 k tok Redirect). }
 eexists;eexists;eexists. split;first exact Next.
 rewrite/IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.live_origins/IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.slot_origins(proj1 Slots)(proj2 Slots). reflexivity.
Qed.
Print Assumptions actual_step.
End IMCRedirectLiveStep.
