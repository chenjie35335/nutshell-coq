From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCJointInvariantDraft FrontendDecoderOwnerLedger DUTFrontendPipelineHistory IMCPCPayloadEquality IMCPCCompleteLiveSources IMCPCMaterializedLiveOrder.

Module IMCPCActualLiveMaterialization.
Import IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.

Definition origin(c:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell):DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin:=Some(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store c).
Definition decorate(index:nat->seq IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_cause)(c:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell):=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.CFCell(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c)(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store c)(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_stage c)(index(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c)).
Lemma projected index cells:map origin(map(decorate index)cells)=map origin cells.
Proof. rewrite -map_comp. apply eq_map. by move=>c. Qed.
Lemma labels index cells:forall c,List.In c(map(decorate index)cells) ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes c=index(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c).
Proof. move=>c Member. apply List.in_map_iff in Member as[old[Same Member]]. subst c. reflexivity. Qed.
Lemma aligned_sources choices initial whole left right:
 List.Forall2 IMCPCPayloadEquality.IMCPCPayloadEquality.same_payload left right ->
 (forall c,List.In c left ->forall cause,List.In cause(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes c) ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_sources choices initial whole cause) ->
 forall c,List.In c right ->forall cause,List.In cause(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes c) ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_sources choices initial whole cause.
Proof.
 move=>Align. induction Align as[|a b xs ys Same Align IH];first by move=>_ c.
 move=>Sources c[At|InTail]cause Member.
 - subst c. have Causes:=congr1 snd Same. change(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes a=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes b)in Causes.
   apply(Sources a(or_introl Logic.eq_refl)cause). by rewrite Causes.
 - exact(IH(fun c InOld=>Sources c(or_intror InOld))c InTail cause Member).
Qed.
Theorem actual_cells choices initial whole current entry last origins items sources owners index logical:
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current entry last origins items sources owners ->
 map origin logical=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.live_origins choices current entry items sources owners ->
 (forall c,List.In c logical ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes c=index(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c)) ->
 (forall c,List.In c logical ->forall cause,List.In cause(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes c) ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_sources choices initial whole cause) ->
 exists cells,
 map origin cells=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.live_origins choices current entry items sources owners /\
 (forall c,List.In c cells ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.source_binding choices initial whole current owners c) /\
 StronglySorted(fun a b=>Nat.lt(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id a)(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id b))cells /\
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.wb_binding choices current cells /\IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.ex_binding choices current cells /\
 (forall c,List.In c cells ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes c=index(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c)) /\
 List.Forall2 IMCPCPayloadEquality.IMCPCPayloadEquality.same_payload logical cells.
Proof.
 move=>Flow Logical Labels Sources.
 have[bare[Projection[Bindings[WB EX]]]]:=IMCPCCompleteLiveSources.IMCPCCompleteLiveSources.actual_current choices initial whole current entry last origins items sources owners Flow.
 set cells:=map(decorate index)bare.
 have Projected:map origin cells=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.live_origins choices current entry items sources owners.
 { rewrite/cells projected. exact Projection. }
 have Align:List.Forall2 IMCPCPayloadEquality.IMCPCPayloadEquality.same_payload logical cells.
 { apply(IMCPCPayloadEquality.IMCPCPayloadEquality.from_origins index logical cells);[by rewrite Logical Projected|exact Labels|exact(labels index bare)]. }
 have ActualSources:=aligned_sources choices initial whole logical cells Align Sources.
 exists cells. split;first exact Projected. split.
 - move=>c Member. have InCells:=Member. apply List.in_map_iff in Member as[old[Same Member]]. subst c.
   have[Reached[Capture[Age[Owner Raw]]]]:=Bindings old Member.
   split;first exact Reached. split;first exact Capture. split;first exact Age. split;first exact Owner.
   exact(ActualSources _ InCells).
 - split.
   + exact(IMCPCMaterializedLiveOrder.IMCPCMaterializedLiveOrder.actual_cells_order choices initial whole current entry last origins items sources owners cells Flow Projected).
   + split.
     * move=>owner Token. have[c[rest[Shape[Stage PC]]]]:=WB owner Token.
       exists(decorate index c),(map(decorate index)rest). split;first by rewrite/cells Shape.
       exact(conj Stage PC).
     * split.
       -- move=>owner Token. have[c[Member[Stage PC]]]:=EX owner Token.
          exists(decorate index c). split;last exact(conj Stage PC). apply List.in_map. exact Member.
       -- exact(conj(labels index bare)Align).
Qed.
End IMCPCActualLiveMaterialization.
