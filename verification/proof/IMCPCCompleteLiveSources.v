From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require IMCPCOwnerCellSources IMCPCFrontendCellSources.
Module IMCPCCompleteLiveSources.
Definition origin(c:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell):DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin:=Some(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store c).
Lemma wb_cells choices initial whole current entry last origins items sources owners:
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current entry last origins items sources owners ->
 exists cells,map origin cells=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.slot_origins owners(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)) /\
 List.Forall(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.source_binding choices initial whole current owners)cells /\
 forall tail,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.wb_binding choices current(cells++tail).
Proof.
 move=>Flow. case Token:(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current))=>[owner|].
 - have[id[capture[At[Bind PC]]]]:=IMCPCOwnerCellSources.IMCPCOwnerCellSources.actual_wb choices initial whole current entry last origins items sources owners owner Flow Token.
   exists[::IMCPCOwnerCellSources.IMCPCOwnerCellSources.owner_cell id capture owner true]. split.
   + cbn[IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.slot_origins origin IMCPCOwnerCellSources.IMCPCOwnerCellSources.owner_cell IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store]. by rewrite At.
   + split;first by constructor;[exact Bind|constructor].
     move=>tail other Slot. rewrite Token in Slot. injection Slot as Same. subst other.
     exists(IMCPCOwnerCellSources.IMCPCOwnerCellSources.owner_cell id capture owner true),tail. split;first reflexivity. split;first reflexivity. exact PC.
 - exists[::]. split;first reflexivity. split;first constructor.
   by move=>tail owner Slot;rewrite Token in Slot.
Qed.
Lemma ex_cells choices initial whole current entry last origins items sources owners:
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current entry last origins items sources owners ->
 exists cells,map origin cells=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.slot_origins owners(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)) /\
 List.Forall(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.source_binding choices initial whole current owners)cells /\
 forall prefix suffix,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.ex_binding choices current(prefix++cells++suffix).
Proof.
 move=>Flow. case Token:(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current))=>[owner|].
 - have[id[capture[At[Bind PC]]]]:=IMCPCOwnerCellSources.IMCPCOwnerCellSources.actual_ex choices initial whole current entry last origins items sources owners owner Flow Token.
   exists[::IMCPCOwnerCellSources.IMCPCOwnerCellSources.owner_cell id capture owner false]. split.
   + cbn[IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.slot_origins origin IMCPCOwnerCellSources.IMCPCOwnerCellSources.owner_cell IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store]. by rewrite At.
   + split;first by constructor;[exact Bind|constructor].
     move=>prefix suffix other Slot. rewrite Token in Slot. injection Slot as Same. subst other.
     exists(IMCPCOwnerCellSources.IMCPCOwnerCellSources.owner_cell id capture owner false). split.
     * apply List.in_or_app. right. by left.
     * split;first reflexivity. exact PC.
 - exists[::]. split;first reflexivity. split;first constructor.
   by move=>prefix suffix owner Slot;rewrite Token in Slot.
Qed.
Lemma packet_cells choices initial whole current owners sources packets:
 (forall packet,List.In packet packets ->exists id capture,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.decoder_origin sources packet=Some(id,capture) /\
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.source_binding choices initial whole current owners(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.CFCell id capture(IMCPCFrontendCellSources.IMCPCFrontendCellSources.decoder_stage packet)[::])) ->
 exists cells,map origin cells=map(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.decoder_origin sources)packets /\
 List.Forall(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.source_binding choices initial whole current owners)cells.
Proof.
 induction packets as[|packet rest IH];move=>Sources.
 - exists[::]. split;[reflexivity|constructor].
 - have[id[capture[At Bind]]]:=Sources packet(or_introl Logic.eq_refl).
   have[tail[Projected All]]:=IH(fun p Member=>Sources p(or_intror Member)).
   exists(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.CFCell id capture(IMCPCFrontendCellSources.IMCPCFrontendCellSources.decoder_stage packet)[::]::tail). split.
   + change(Some(id,capture)::map origin tail=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.decoder_origin sources packet::map(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.decoder_origin sources)rest). by rewrite At Projected.
   + constructor;assumption.
Qed.
Lemma buffer_cells choices initial whole current entry last origins items sources owners:
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current entry last origins items sources owners ->
 exists cells,map origin cells=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.buffered_origins entry /\
 List.Forall(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.source_binding choices initial whole current owners)cells.
Proof.
 move=>Flow. destruct entry as[[id capture]|].
 - exists[::IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.CFCell id capture IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Buffered[::]]. split;first reflexivity.
   constructor;last constructor. exact(IMCPCFrontendCellSources.IMCPCFrontendCellSources.actual_buffered choices initial whole current _ last origins items sources owners id capture Flow Logic.eq_refl).
 - exists[::]. split;[reflexivity|constructor].
Qed.
Theorem actual_current choices initial whole current entry last origins items sources owners:
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current entry last origins items sources owners ->
 exists cells,map origin cells=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.live_origins choices current entry items sources owners /\
 (forall c,List.In c cells ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.source_binding choices initial whole current owners c) /\
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.wb_binding choices current cells /\IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.ex_binding choices current cells.
Proof.
 move=>Flow.
 have[wbcells[WBMap[WBAll WBFields]]]:=wb_cells choices initial whole current entry last origins items sources owners Flow.
 have[excells[EXMap[EXAll EXFields]]]:=ex_cells choices initial whole current entry last origins items sources owners Flow.
 have[dcells[DMap DAll]]:=packet_cells choices initial whole current owners sources items(fun packet Member=>IMCPCFrontendCellSources.IMCPCFrontendCellSources.actual_decoder choices initial whole current entry last origins items sources owners packet Flow Member).
 have[bcells[BMap BAll]]:=buffer_cells choices initial whole current entry last origins items sources owners Flow.
 exists(wbcells++excells++dcells++bcells). split.
 - unfold IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.live_origins. by rewrite !map_cat WBMap EXMap DMap BMap.
 - have All:List.Forall(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.source_binding choices initial whole current owners)(wbcells++excells++dcells++bcells).
   { apply List.Forall_app. split;first exact WBAll. apply List.Forall_app. split;first exact EXAll. apply List.Forall_app. exact(conj DAll BAll). }
   split;first exact(proj1(@List.Forall_forall IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell _ _)All).
   split;[exact(WBFields _)|exact(EXFields _ _)].
Qed.
Definition component choices initial whole(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Prop:=
 exists entry last origins items sources owners,FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current entry last origins items sources owners /\
 exists cells,map origin cells=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.live_origins choices current entry items sources owners /\
 (forall c,List.In c cells ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.source_binding choices initial whole current owners c) /\
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.wb_binding choices current cells /\IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.ex_binding choices current cells.
Theorem actual_next choices initial whole before after entry last origins items sources owners:
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole before entry last origins items sources owners ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::NutCoreModel.lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 component choices initial whole after.
Proof.
 move=>Flow Link Eval.
 have Next:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.step choices initial whole before after entry last origins items sources owners Flow Link Eval.
 have Cells:=actual_current choices initial whole after _ _ _ _ _ _ Next.
 eexists;eexists;eexists;eexists;eexists;eexists. split;first exact Next. exact Cells.
Qed.
End IMCPCCompleteLiveSources.
