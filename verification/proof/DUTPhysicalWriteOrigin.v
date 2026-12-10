From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTForwardingSelectedWriter ScoreboardWBWriterOrigin.
Module DUTPhysicalWriteOrigin.
Theorem write_resident {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)index:
 Store.acc 8029%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 8027%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 5 index ->
 ScoreboardCoverageBase.ScoreboardCoverageBase.resident_writer(ActualRegisterLane.ActualRegisterLane.lane_store view)7568%num 7476%num 7474%num index.
Proof.
 move=>Write Destination.
 have [Wen Live]:=proj1(EffectiveWriteIntent.EffectiveWriteIntent.wb_qualified_write_iff view)Write.
 have LiveAlias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 7921%num 7568%num 1
 ltac:(apply EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.control_equation_pending;cbn[EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.control_equation_statements List.In];tauto)
 ltac:(apply WBUControlFields.WBUControlFields.control_type;cbn[WBUControlBindings.WBUControlBindings.control_frontier List.In];tauto).
 rewrite LiveAlias in Live.
 rewrite(WBUControlFields.WBUControlFields.observed_wen_payload view)in Wen.
 unfold ScoreboardCoverageBase.ScoreboardCoverageBase.resident_writer.
 split;first by rewrite Live. split;first by rewrite Wen.
 rewrite -(WBUControlFields.WBUControlFields.observed_dest view). exact Destination.
Qed.
Theorem next_write_resident choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)index:
 Store.acc 8029%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::true] ->
 Store.acc 8027%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 5 index ->
 ScoreboardCoverageBase.ScoreboardCoverageBase.resident_writer(ActualRegisterLane.ActualRegisterLane.lane_store before)7680%num 7588%num 7586%num index.
Proof.
 move=>Write Destination.
 exact(proj2(ScoreboardWBWriterOrigin.ScoreboardWBWriterOrigin.next_wb_writer_origin choices p0 p1 older i0 s0 i1 s1 before after index(write_resident after index Write Destination))).
Qed.
Print Assumptions next_write_resident.
Lemma nonzero_write {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 8029%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 8029%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 rewrite(EffectiveWriteIntent.EffectiveWriteIntent.wb_qualified_write view).
 destruct((~~is_zero(Store.acc 7875%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) && (~~is_zero(Store.acc 7921%num(ActualRegisterLane.ActualRegisterLane.lane_store view))));[intro H;reflexivity|discriminate].
Qed.
End DUTPhysicalWriteOrigin.
