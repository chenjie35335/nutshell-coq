From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Store.
From NutProof Require FrontendLiveCaptureOrder.
Module IMPCMaterializedLiveOrder.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module O:=FrontendLiveCaptureOrder.FrontendLiveCaptureOrder.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Definition origin(c:J.cell):DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin:=Some(J.capture_id c,J.capture_store c).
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
 map O.origin_id(map origin cells)=map J.capture_id cells.
Proof. rewrite -map_comp. apply eq_map. move=>c. reflexivity. Qed.
Theorem actual_cells_order choices initial whole current entry last origins items sources owners cells:
 G.flow choices initial whole current entry last origins items sources owners ->
 map origin cells=J.live_origins choices current entry items sources owners ->
 StronglySorted(fun a b=>Nat.lt(J.capture_id a)(J.capture_id b))cells.
Proof.
 move=>Flow Projection. apply(sorted_from_map J.cell J.capture_id cells).
 rewrite -(projected_ids cells)Projection.
 exact(O.actual_order _ _ _ _ _ _ _ _ _ _ Flow).
Qed.
Print Assumptions actual_cells_order.
End IMPCMaterializedLiveOrder.
