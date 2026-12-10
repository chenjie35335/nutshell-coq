From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTDecoderFieldViews SourceKindTableSemantics.
Module DUTSourceKindTable.
Lemma row_member second : List.In (SourceKindTableSemantics.SourceKindTableSemantics.nodes second) DUTDecoderTableBindings.DUTDecoderTableBindings.rows.
Proof. destruct second; vm_compute; repeat (first [left; reflexivity|right]). Qed.
Lemma singleton (word:bits) : size word = 1 -> exists bit, word = [::bit].
Proof. destruct word as [|bit rest]; [discriminate|]. destruct rest; [eauto|discriminate]. Qed.
Theorem actual_table {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 exists tag lui, tag<16 /\
 Store.acc (SourceKindTableSemantics.SourceKindTableSemantics.tag_id second) (ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4 tag /\
 Store.acc (SourceKindTableSemantics.SourceKindTableSemantics.lui_id second) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::lui] /\
 forall row, row<5 ->
 Store.acc (nth (0%num) (SourceKindTableSemantics.SourceKindTableSemantics.outputs second) row) (ActualRegisterLane.ActualRegisterLane.lane_store view)= [::nth false (SourceKindTableSemantics.SourceKindTableSemantics.expected tag lui) row].
Proof.
 have Tag:TE.vtyp (SourceKindTableSemantics.SourceKindTableSemantics.tag_id second) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 /\
 size (Store.acc (SourceKindTableSemantics.SourceKindTableSemantics.tag_id second) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 4.
 { destruct second; [exact (DUTDecoderFieldViews.DUTDecoderFieldViews.field_48580 view)|exact (DUTDecoderFieldViews.DUTDecoderFieldViews.field_49965 view)]. }
 have Lui:TE.vtyp (SourceKindTableSemantics.SourceKindTableSemantics.lui_id second) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size (Store.acc (SourceKindTableSemantics.SourceKindTableSemantics.lui_id second) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1.
 { destruct second; [exact (DUTDecoderFieldViews.DUTDecoderFieldViews.field_48603 view)|exact (DUTDecoderFieldViews.DUTDecoderFieldViews.field_49988 view)]. }
 destruct Tag as [TagType TagWidth]. destruct Lui as [LuiType LuiWidth].
 have [Bound Encoding]:=DUTDecoderFieldViews.DUTDecoderFieldViews.encoded_word _ _ TagWidth.
 have [lui LuiValue]:=singleton _ LuiWidth.
 exists (to_nat (Store.acc (SourceKindTableSemantics.SourceKindTableSemantics.tag_id second) (ActualRegisterLane.ActualRegisterLane.lane_store view))),lui.
 split; [exact Bound|]. split; [exact Encoding|]. split; [exact LuiValue|]. intros row Row.
 have Frontier:ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view)
 (SourceKindTableSemantics.SourceKindTableSemantics.frontier second (to_nat (Store.acc (SourceKindTableSemantics.SourceKindTableSemantics.tag_id second) (ActualRegisterLane.ActualRegisterLane.lane_store view))) lui).
 { constructor; [split; assumption|]. constructor; [split; assumption|]. constructor. }
 have Equations:=DUTDecoderTableBindings.DUTDecoderTableBindings.row_equations view _ (row_member second).
 have Certificate:=SourceKindTableSemantics.SourceKindTableSemantics.table_certificate second _ lui Bound.
 have Member:List.In row (iota 0 5).
 { destruct row as [|[|[|[|[|row]]]]]; try discriminate Row; simpl; tauto. }
 have Checked:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member nat _ _ row Certificate Member.
 exact (proj2 (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::] _ _ Frontier Equations Checked)).
Qed.
Print Assumptions actual_table.
End DUTSourceKindTable.
