From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTQueuePointerFacts DUTQueueEnqueueCanonicalOutputs DUTQueueHeadView DUTQueueFlushView.
Module DUTQueueHeadCanonical.
Lemma field_fact te store fields identifier typ word :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store fields -> List.In (identifier,(typ,word)) fields ->
 TE.vtyp identifier te=typ /\ Store.acc identifier store=word.
Proof. move=> Facts Member. exact ((proj1 (List.Forall_forall _ _) Facts) _ Member). Qed.
Theorem actual_outputs choices phase previous inputs states
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)
 (facts:DUTQueuePointerFacts.DUTQueuePointerFacts.pointer_facts (ActualRegisterLane.ActualRegisterLane.lane_store after)) :
 let store:=ActualRegisterLane.ActualRegisterLane.lane_store after in
 let head:=to_nat (Store.acc (314%num) store) in
 let tail:=to_nat (Store.acc (312%num) store) in
 let available:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow head tail in
 exists v0 v1 flush,
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types after) store (DUTQueueEnqueueControl.DUTQueueEnqueueControl.frontier available v0 v1) /\
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types after) store (DUTQueueEnqueueControl.DUTQueueEnqueueControl.targets available v0 v1) /\
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types after) store (DUTQueueHeadControl.DUTQueueHeadControl.targets head v0 v1 (available && (v0 || v1)) flush) /\
 Store.acc (1876%num) store=[::flush].
Proof.
 cbn zeta.
 have [Head Encoding]:=DUTQueuePointerFacts.DUTQueuePointerFacts.head_index _ facts.
 have [v0 [v1 [Input Output]]]:=DUTQueueEnqueueCanonicalOutputs.DUTQueueEnqueueCanonicalOutputs.actual_outputs _ _ _ _ _ after facts.
 have [FlushType [flush Flush]]:=DUTQueueFlushView.DUTQueueFlushView.actual_flush after.
 set available:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow (to_nat (Store.acc (314%num) (ActualRegisterLane.ActualRegisterLane.lane_store after))) (to_nat (Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store after))).
 have V0:=field_fact _ _ _ (2223%num) (Fuint 1) [::v0] Input ltac:(cbn [DUTQueueEnqueueControl.DUTQueueEnqueueControl.frontier List.In];tauto).
 have V1:=field_fact _ _ _ (2221%num) (Fuint 1) [::v1] Input ltac:(cbn [DUTQueueEnqueueControl.DUTQueueEnqueueControl.frontier List.In];tauto).
 have Wen:=field_fact _ _ _ (2225%num) (Fuint 1) [::available && (v0 || v1)] Output ltac:(cbn [DUTQueueEnqueueControl.DUTQueueEnqueueControl.targets List.In];tauto).
 have Frontier : ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types after) (ActualRegisterLane.ActualRegisterLane.lane_store after)
 (DUTQueueHeadControl.DUTQueueHeadControl.frontier (to_nat (Store.acc (314%num) (ActualRegisterLane.ActualRegisterLane.lane_store after))) v0 v1 (available && (v0 || v1)) flush).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,DUTQueueHeadControl.DUTQueueHeadControl.frontier.
 apply List.Forall_cons; [split; [apply DUTQueueAllowView.DUTQueueAllowView.field_type; cbn [DUTQueueAllowView.DUTQueueAllowView.typed_fields List.In];tauto|exact Encoding]|].
 apply List.Forall_cons; [exact V0|].
 apply List.Forall_cons; [exact V1|].
 apply List.Forall_cons; [exact Wen|].
 apply List.Forall_cons; [split; [exact FlushType|exact Flush]|constructor]. }
 exists v0,v1,flush. split; first exact Input. split; first exact Output. split; last exact Flush.
 unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts. apply List.Forall_forall. move=> [identifier [typ word]] Member.
 exact (DUTQueueHeadControl.DUTQueueHeadControl.control_value choices phase [::] _ _ _ v0 v1 (available && (v0 || v1)) flush identifier typ word
 Head Frontier (DUTQueueHeadView.DUTQueueHeadView.actual_equations _ _ _ _ _ after) Member).
Qed.
Print Assumptions actual_outputs.
End DUTQueueHeadCanonical.
