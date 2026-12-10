From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTDecoderFieldViews.
Module DUTRVCRegisterLookup.
Lemma actual_rows : DUTDecoderTableBindings.DUTDecoderTableBindings.rvc_rows=RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.tables.
Proof. vm_compute. reflexivity. Qed.
Lemma row_member which : which<4 -> List.In (RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.nodes which) DUTDecoderTableBindings.DUTDecoderTableBindings.rows.
Proof.
 intro Bound. unfold DUTDecoderTableBindings.DUTDecoderTableBindings.rows. apply List.in_or_app. left. rewrite actual_rows.
 destruct which as [|[|[|[|which]]]]; try discriminate Bound;
 cbn [RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.nodes RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.tables nth]; repeat (first [left; reflexivity|right]).
Qed.
Lemma actual_equations {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) which : which<4 ->
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view)) (RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.nodes which).
Proof.
 intro Bound. exact (DUTDecoderTableBindings.DUTDecoderTableBindings.row_equations view _ (row_member which Bound)).
Qed.
Definition word_at store which field := Store.acc (DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_id which field) store.
Theorem actual_lookup {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) which : which<4 ->
 Store.acc (nth (0%num) RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.outputs which) (ActualRegisterLane.ActualRegisterLane.lane_store view)=
 RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.selected (to_nat (Store.acc (DUTDecoderFieldViews.DUTDecoderFieldViews.tag_id which) (ActualRegisterLane.ActualRegisterLane.lane_store view)))
 (word_at (ActualRegisterLane.ActualRegisterLane.lane_store view) which 0) (word_at (ActualRegisterLane.ActualRegisterLane.lane_store view) which 1)
 (word_at (ActualRegisterLane.ActualRegisterLane.lane_store view) which 2) (word_at (ActualRegisterLane.ActualRegisterLane.lane_store view) which 3)
 (word_at (ActualRegisterLane.ActualRegisterLane.lane_store view) which 4) (word_at (ActualRegisterLane.ActualRegisterLane.lane_store view) which 5) (word_at (ActualRegisterLane.ActualRegisterLane.lane_store view) which 6).
Proof.
 intro Bound.
 have [TagType TagWidth]:=DUTDecoderFieldViews.DUTDecoderFieldViews.tag_view view which Bound.
 have [TagBound Encoding]:=DUTDecoderFieldViews.DUTDecoderFieldViews.encoded_word _ _ TagWidth.
 have [T0 W0]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view which 0 Bound (erefl true).
 have [T1 W1]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view which 1 Bound (erefl true).
 have [T2 W2]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view which 2 Bound (erefl true).
 have [T3 W3]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view which 3 Bound (erefl true).
 have [T4 W4]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view which 4 Bound (erefl true).
 have [T5 W5]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view which 5 Bound (erefl true).
 have [T6 W6]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view which 6 Bound (erefl true).
 have Frontier:ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view)
 (RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.frontier which (to_nat (Store.acc (DUTDecoderFieldViews.DUTDecoderFieldViews.tag_id which) (ActualRegisterLane.ActualRegisterLane.lane_store view)))
 (word_at (ActualRegisterLane.ActualRegisterLane.lane_store view) which 0) (word_at (ActualRegisterLane.ActualRegisterLane.lane_store view) which 1)
 (word_at (ActualRegisterLane.ActualRegisterLane.lane_store view) which 2) (word_at (ActualRegisterLane.ActualRegisterLane.lane_store view) which 3)
 (word_at (ActualRegisterLane.ActualRegisterLane.lane_store view) which 4) (word_at (ActualRegisterLane.ActualRegisterLane.lane_store view) which 5) (word_at (ActualRegisterLane.ActualRegisterLane.lane_store view) which 6)).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.frontier.
   apply List.Forall_cons; [split;[exact TagType|exact Encoding]|].
   apply List.Forall_cons; [split;[exact T0|reflexivity]|].
   apply List.Forall_cons; [split;[exact T1|reflexivity]|].
   apply List.Forall_cons; [split;[exact T2|reflexivity]|].
   apply List.Forall_cons; [split;[exact T3|reflexivity]|].
   apply List.Forall_cons; [split;[exact T4|reflexivity]|].
   apply List.Forall_cons; [split;[exact T5|reflexivity]|].
   apply List.Forall_cons; [split;[exact T6|reflexivity]|].
   constructor. }
 exact (proj2 (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::] _ _ Frontier (actual_equations view which Bound)
 (RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.lookup_certificate which _ _ _ _ _ _ _ _ Bound TagBound W0 W1 W2 W3 W4 W5 W6))).
Qed.
Print Assumptions actual_lookup.
End DUTRVCRegisterLookup.
