From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Store.
From NutProof Require IMCPCJointInvariantDraft IMCFrontendLiveCaptureOrder.
Module IMCPCMaterializedLiveOrder.
Definition origin(c:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell):DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin:=Some(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store c).
Lemma sorted_from_map (A:Type)(f:A->nat)(cells:seq A):
 StronglySorted Nat.lt(map f cells)->StronglySorted(fun a b=>Nat.lt(f a)(f b))cells.
Proof.
 induction cells as[|c cells IH];move=>Order;first constructor.
 inversion Order as[|h rest Tail All];subst h rest.
 constructor;first exact(IH Tail).
 apply/List.Forall_forall. move=>other Member.
 apply(proj1(List.Forall_forall _ _)All(f other)). apply List.in_map. exact Member.
Qed.
Lemma projected_ids cells:
 map IMCFrontendLiveCaptureOrder.IMCFrontendLiveCaptureOrder.origin_id(map origin cells)=map IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id cells.
Proof. rewrite -map_comp. apply eq_map. move=>c. reflexivity. Qed.
Theorem actual_cells_order choices initial whole current entry last origins items sources owners cells:
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current entry last origins items sources owners ->
 map origin cells=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.live_origins choices current entry items sources owners ->
 StronglySorted(fun a b=>Nat.lt(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id a)(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id b))cells.
Proof.
 move=>Flow Projection. apply(sorted_from_map IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id cells).
 rewrite -(projected_ids cells)Projection.
 exact(IMCFrontendLiveCaptureOrder.IMCFrontendLiveCaptureOrder.actual_order _ _ _ _ _ _ _ _ _ _ Flow).
Qed.
End IMCPCMaterializedLiveOrder.
