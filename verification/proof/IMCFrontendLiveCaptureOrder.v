From Coq Require Import List ZArith Lia Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require FrontendGivenOwnerCaptureOrder IMCPCJointInvariantDraft FrontendOwnerLiveSources.
Module IMCFrontendLiveCaptureOrder.
Definition origin_id(source:DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin):nat:=
 match source with Some(id,_)=>id|None=>0 end.
Lemma sorted_cross xs ys:
 StronglySorted Nat.lt(xs++ys) ->forall x y,List.In x xs ->List.In y ys ->Nat.lt x y.
Proof.
 induction xs as[|h xs IH];first by cbn;intros.
 move=>Order x y Member Other. inversion Order as[|a rest Tail All];subst a rest.
 destruct Member as[Same|Member].
 - subst x. apply(proj1(List.Forall_forall _ _)All y). apply List.in_or_app;right;exact Other.
 - exact(IH Tail x y Member Other).
Qed.
Lemma sorted_cat xs ys:
 StronglySorted Nat.lt xs ->StronglySorted Nat.lt ys ->
 (forall x y,List.In x xs ->List.In y ys ->Nat.lt x y) ->StronglySorted Nat.lt(xs++ys).
Proof.
 move=>Order. induction Order as[|h xs Order IH All];move=>Tail Cross;cbn;first exact Tail.
 constructor.
 - apply IH;first exact Tail. move=>x y Member Other. apply(Cross x y);[right;exact Member|exact Other].
 - apply List.Forall_app. split;first exact All.
   apply/List.Forall_forall. move=>y Member. apply(Cross h y);[left;reflexivity|exact Member].
Qed.
Lemma sorted_right xs ys:StronglySorted Nat.lt(xs++ys)->StronglySorted Nat.lt ys.
Proof.
 induction xs as[|h xs IH];first exact(fun Order=>Order).
 move=>Order. inversion Order as[|a rest Tail All];subst a rest. exact(IH Tail).
Qed.
Lemma slot_sources choices initial whole current entry last origins items sources owners owner:
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current entry last origins items sources owners ->
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner \/EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner) ->
 exists id capture,owners owner=Some(id,capture).
Proof.
 move=>Flow Slot. have Both:EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner \/EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner \/EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner by tauto.
 have[issue[id[capture[At[Owner Rest]]]]]:=FrontendOwnerLiveSources.FrontendOwnerLiveSources.live_source _ _ _ _ _ _ _ _ _ _ owner Flow Both.
 exists id,capture. exact Owner.
Qed.
Lemma slots_order choices initial whole current entry last origins items sources owners issued:
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current entry last origins items sources owners ->
 (forall owner id capture,owners owner=Some(id,capture) ->List.In id issued) ->FrontendOwnerCaptureOrderEmbedding.FrontendOwnerCaptureOrderEmbedding.embedding owners ->
 let ids:=map origin_id(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.slot_origins owners(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current))++IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.slot_origins owners(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)))in
 StronglySorted Nat.lt ids /\List.Forall(fun id=>List.In id issued)ids.
Proof.
 move=>Flow Members Embedding.
 have History:=FrontendOwnerLiveSources.FrontendOwnerLiveSources.history _ _ _ _ _ _ _ _ _ _ Flow.
 have[seen Order]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order _ _ _ _ (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ History).
 have Earlier:EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.precedes(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current))(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)).
 { unfold EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.token_order in Order. tauto. }
 case WB:(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current))=>[wb|];case EX:(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current))=>[ex|].
 - have[iw[cw AtW]]:=slot_sources _ _ _ _ _ _ _ _ _ _ wb Flow(or_introl WB).
   have[ie[ce AtE]]:=slot_sources _ _ _ _ _ _ _ _ _ _ ex Flow(or_intror EX).
   rewrite/IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.slot_origins AtW AtE /=. split.
   + constructor;first by constructor;constructor. constructor;last constructor.
     apply(Embedding wb iw cw ex ie ce AtW AtE). rewrite WB EX in Earlier. exact Earlier.
   + constructor;first exact(Members _ _ _ AtW). constructor;[exact(Members _ _ _ AtE)|constructor].
 - have[iw[cw AtW]]:=slot_sources _ _ _ _ _ _ _ _ _ _ wb Flow(or_introl WB).
   rewrite/IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.slot_origins AtW /=. split;[by constructor;constructor|constructor;[exact(Members _ _ _ AtW)|constructor]].
 - have[ie[ce AtE]]:=slot_sources _ _ _ _ _ _ _ _ _ _ ex Flow(or_intror EX).
   rewrite/IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.slot_origins AtE /=. split;[by constructor;constructor|constructor;[exact(Members _ _ _ AtE)|constructor]].
 - split;constructor.
Qed.
Lemma decoder_ids sources items:
 map origin_id(map(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.decoder_origin sources)items)=FrontendDecoderCaptureOrder.FrontendDecoderCaptureOrder.ids sources items.
Proof.
 rewrite/FrontendDecoderCaptureOrder.FrontendDecoderCaptureOrder.ids/FrontendDecoderCaptureFIFO.FrontendDecoderCaptureFIFO.labels -!map_comp. apply eq_map. move=>packet.
 destruct packet as[|enqueue second store];first reflexivity.
 change(origin_id(sources enqueue)=odflt 0(option_map fst(sources enqueue))).
 destruct(sources enqueue)as[[id capture]|];reflexivity.
Qed.
Theorem actual_order choices initial whole current entry last origins items sources owners:
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current entry last origins items sources owners ->
 StronglySorted Nat.lt(map origin_id(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.live_origins choices current entry items sources owners)).
Proof.
 move=>Flow.
 have[issued[Issued[Members Embedding]]]:=FrontendGivenOwnerCaptureOrder.FrontendGivenOwnerCaptureOrder.given_flow _ _ _ _ _ _ _ _ _ _ Flow.
 have[Order Bound]:=FrontendDecoderIssuedCaptureOrder.FrontendDecoderIssuedCaptureOrder.actual_order _ _ _ _ _ _ _ _ _ _ Issued.
 have[SlotOrder SlotMembers]:=slots_order _ _ _ _ _ _ _ _ _ _ issued Flow Members Embedding.
 have Decoder:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.decoder_flow _ _ _ _ _ _ _ _ _ _ Flow.
 have[Front Queue]:=FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.histories _ _ _ _ _ _ _ _ _ Decoder.
 have[History BufferOrder]:=FrontendCFConsumeOrder.FrontendCFConsumeOrder.flow_facts _ _ _ _ _ _ Front.
 set slots:=map origin_id(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.slot_origins owners(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current))++IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.slot_origins owners(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current))).
 have PrefixOrder:StronglySorted Nat.lt(slots++FrontendDecoderCaptureOrder.FrontendDecoderCaptureOrder.ids sources items).
 { apply sorted_cat;first exact SlotOrder.
   - exact(sorted_right issued _ Order).
   - move=>x y InSlot InQueue. exact(sorted_cross _ _ Order x y(proj1(List.Forall_forall _ _)SlotMembers x InSlot)InQueue). }
 have PrefixBound:List.Forall(FrontendDecoderCaptureOrder.FrontendDecoderCaptureOrder.upper last)(slots++FrontendDecoderCaptureOrder.FrontendDecoderCaptureOrder.ids sources items).
 { apply List.Forall_app. split.
   - apply/List.Forall_forall. move=>x InSlot.
     apply(proj1(List.Forall_forall _ _)Bound x). apply List.in_or_app;left. exact(proj1(List.Forall_forall _ _)SlotMembers x InSlot).
   - apply List.Forall_app in Bound. exact(proj2 Bound). }
 have Fold:slots=map origin_id(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.slot_origins owners(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)))++map origin_id(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.slot_origins owners(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current))) by rewrite/slots map_cat.
 unfold IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.live_origins. rewrite !map_cat decoder_ids !catA -Fold.
 apply sorted_cat;first exact PrefixOrder.
 - destruct entry as[[id capture]|];cbn[IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.buffered_origins origin_id];constructor;constructor.
 - destruct entry as[[id capture]|];last by cbn[IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.buffered_origins];intros;contradiction.
   cbn[IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.buffered_origins origin_id]. move=>x y Member [Same|Empty];last contradiction. subst y.
   have Upper:=proj1(List.Forall_forall _ _)PrefixBound x Member.
   destruct BufferOrder as[_[Age Before]]. destruct last as[old|];cbn[FrontendDecoderCaptureOrder.FrontendDecoderCaptureOrder.upper EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.precedes]in Upper,Before;cbn[origin_id];lia.
Qed.
End IMCFrontendLiveCaptureOrder.
