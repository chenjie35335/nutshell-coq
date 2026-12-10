From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require IMPCOwnerCellSources IMPCFrontendCellSources.
Module IMPCCompleteLiveSources.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module O:=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.
Module PH:=DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.
Module WB:=IMPCOwnerCellSources.IMPCOwnerCellSources.
Module Front:=IMPCFrontendCellSources.IMPCFrontendCellSources.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Definition origin(c:J.cell):PH.origin:=Some(J.capture_id c,J.capture_store c).
Lemma wb_cells choices initial whole current entry last origins items sources owners:
 G.flow choices initial whole current entry last origins items sources owners ->
 exists cells,map origin cells=J.slot_origins owners(T.wb_token(P.tokens choices current)) /\
 List.Forall(J.source_binding choices initial whole current owners)cells /\
 forall tail,J.wb_binding choices current(cells++tail).
Proof.
 move=>Flow. case Token:(T.wb_token(P.tokens choices current))=>[owner|].
 - have[id[capture[At[Bind PC]]]]:=WB.actual_wb choices initial whole current entry last origins items sources owners owner Flow Token.
   exists[::WB.owner_cell id capture owner true]. split.
   + cbn[J.slot_origins origin WB.owner_cell J.capture_id J.capture_store]. by rewrite At.
   + split;first by constructor;[exact Bind|constructor].
     move=>tail other Slot. rewrite Token in Slot. injection Slot as Same. subst other.
     exists(WB.owner_cell id capture owner true),tail. split;first reflexivity. split;first reflexivity. exact PC.
 - exists[::]. split;first reflexivity. split;first constructor.
   by move=>tail owner Slot;rewrite Token in Slot.
Qed.
Lemma ex_cells choices initial whole current entry last origins items sources owners:
 G.flow choices initial whole current entry last origins items sources owners ->
 exists cells,map origin cells=J.slot_origins owners(T.ex_token(P.tokens choices current)) /\
 List.Forall(J.source_binding choices initial whole current owners)cells /\
 forall prefix suffix,J.ex_binding choices current(prefix++cells++suffix).
Proof.
 move=>Flow. case Token:(T.ex_token(P.tokens choices current))=>[owner|].
 - have[id[capture[At[Bind PC]]]]:=WB.actual_ex choices initial whole current entry last origins items sources owners owner Flow Token.
   exists[::WB.owner_cell id capture owner false]. split.
   + cbn[J.slot_origins origin WB.owner_cell J.capture_id J.capture_store]. by rewrite At.
   + split;first by constructor;[exact Bind|constructor].
     move=>prefix suffix other Slot. rewrite Token in Slot. injection Slot as Same. subst other.
     exists(WB.owner_cell id capture owner false). split.
     * apply List.in_or_app. right. by left.
     * split;first reflexivity. exact PC.
 - exists[::]. split;first reflexivity. split;first constructor.
   by move=>prefix suffix owner Slot;rewrite Token in Slot.
Qed.
Lemma packet_cells choices initial whole current owners sources packets:
 (forall packet,List.In packet packets ->exists id capture,J.decoder_origin sources packet=Some(id,capture) /\
 J.source_binding choices initial whole current owners(J.CFCell id capture(Front.decoder_stage packet)[::])) ->
 exists cells,map origin cells=map(J.decoder_origin sources)packets /\
 List.Forall(J.source_binding choices initial whole current owners)cells.
Proof.
 induction packets as[|packet rest IH];move=>Sources.
 - exists[::]. split;[reflexivity|constructor].
 - have[id[capture[At Bind]]]:=Sources packet(or_introl Logic.eq_refl).
   have[tail[Projected All]]:=IH(fun p Member=>Sources p(or_intror Member)).
   exists(J.CFCell id capture(Front.decoder_stage packet)[::]::tail). split.
   + change(Some(id,capture)::map origin tail=J.decoder_origin sources packet::map(J.decoder_origin sources)rest). by rewrite At Projected.
   + constructor;assumption.
Qed.
Lemma buffer_cells choices initial whole current entry last origins items sources owners:
 G.flow choices initial whole current entry last origins items sources owners ->
 exists cells,map origin cells=J.buffered_origins entry /\
 List.Forall(J.source_binding choices initial whole current owners)cells.
Proof.
 move=>Flow. destruct entry as[[id capture]|].
 - exists[::J.CFCell id capture J.Buffered[::]]. split;first reflexivity.
   constructor;last constructor. exact(Front.actual_buffered choices initial whole current _ last origins items sources owners id capture Flow Logic.eq_refl).
 - exists[::]. split;[reflexivity|constructor].
Qed.
Theorem actual_current choices initial whole current entry last origins items sources owners:
 G.flow choices initial whole current entry last origins items sources owners ->
 exists cells,map origin cells=J.live_origins choices current entry items sources owners /\
 (forall c,List.In c cells ->J.source_binding choices initial whole current owners c) /\
 J.wb_binding choices current cells /\J.ex_binding choices current cells.
Proof.
 move=>Flow.
 have[wbcells[WBMap[WBAll WBFields]]]:=wb_cells choices initial whole current entry last origins items sources owners Flow.
 have[excells[EXMap[EXAll EXFields]]]:=ex_cells choices initial whole current entry last origins items sources owners Flow.
 have[dcells[DMap DAll]]:=packet_cells choices initial whole current owners sources items(fun packet Member=>Front.actual_decoder choices initial whole current entry last origins items sources owners packet Flow Member).
 have[bcells[BMap BAll]]:=buffer_cells choices initial whole current entry last origins items sources owners Flow.
 exists(wbcells++excells++dcells++bcells). split.
 - unfold J.live_origins. by rewrite !map_cat WBMap EXMap DMap BMap.
 - have All:List.Forall(J.source_binding choices initial whole current owners)(wbcells++excells++dcells++bcells).
   { apply List.Forall_app. split;first exact WBAll. apply List.Forall_app. split;first exact EXAll. apply List.Forall_app. exact(conj DAll BAll). }
   split;first exact(proj1(@List.Forall_forall J.cell _ _)All).
   split;[exact(WBFields _)|exact(EXFields _ _)].
Qed.
Definition component choices initial whole(current:P.point choices):Prop:=
 exists entry last origins items sources owners,G.flow choices initial whole current entry last origins items sources owners /\
 exists cells,map origin cells=J.live_origins choices current entry items sources owners /\
 (forall c,List.In c cells ->J.source_binding choices initial whole current owners c) /\
 J.wb_binding choices current cells /\J.ex_binding choices current cells.
Theorem actual_next choices initial whole before after entry last origins items sources owners:
 G.flow choices initial whole before entry last origins items sources owners ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(P.cycle choices after))1[::NutCoreModel.lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 component choices initial whole after.
Proof.
 move=>Flow Link Eval.
 have Next:=G.step choices initial whole before after entry last origins items sources owners Flow Link Eval.
 have Cells:=actual_current choices initial whole after _ _ _ _ _ _ Next.
 eexists;eexists;eexists;eexists;eexists;eexists. split;first exact Next. exact Cells.
Qed.
Print Assumptions actual_current.
Print Assumptions actual_next.
End IMPCCompleteLiveSources.
