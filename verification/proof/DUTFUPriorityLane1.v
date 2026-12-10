From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTFUPriorityBindings DecoderPriorityProjection ActualRegisterLane.
Module DUTFUPriorityLane1.
Definition value_49646 (store:Store.t) : bits := if is_zero(Store.acc (49523%num) store) then low 3 ([:: true; true]) else low 3 ([:: false; false; true]).
Lemma field_49646 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49646%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49646%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49646%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49646 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 125 (49646%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49523%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; true]) (@Econst VarOrder.T (Fuint 2) [:: true; true]))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49646%num) (49523%num) ((@Econst VarOrder.T (Fuint 3) [:: false; false; true])) ((@Econst VarOrder.T (Fuint 2) [:: true; true])) 3 2 3
 ([:: false; false; true]) ([:: true; true]) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
 Logic.eq_refl Logic.eq_refl Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49646.
 reflexivity.
Qed.
Definition value_49645 (store:Store.t) : bits := if is_zero(Store.acc (49522%num) store) then value_49646 store else low 3 ([:: true; true]).
Lemma field_49645 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49645%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49645%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49645%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49645 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49646 [S49646 V49646]]:=field_49646 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 126 (49645%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49522%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (49646%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49645%num) (49522%num) ((@Econst VarOrder.T (Fuint 2) [:: true; true])) ((@Eref VarOrder.T (49646%num))) 2 3 3
 ([:: true; true]) (Store.acc (49646%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49646 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49646 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49645.
 rewrite V49646.
 reflexivity.
Qed.
Definition value_49644 (store:Store.t) : bits := if is_zero(Store.acc (49520%num) store) then value_49645 store else low 3 ([:: true; true]).
Lemma field_49644 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49644%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49644%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49644%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49644 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49645 [S49645 V49645]]:=field_49645 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 127 (49644%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49520%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (49645%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49644%num) (49520%num) ((@Econst VarOrder.T (Fuint 2) [:: true; true])) ((@Eref VarOrder.T (49645%num))) 2 3 3
 ([:: true; true]) (Store.acc (49645%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49645 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49645 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49644.
 rewrite V49645.
 reflexivity.
Qed.
Definition value_49643 (store:Store.t) : bits := if is_zero(Store.acc (49518%num) store) then value_49644 store else low 3 ([:: true; true]).
Lemma field_49643 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49643%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49643%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49643%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49643 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49644 [S49644 V49644]]:=field_49644 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 128 (49643%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49518%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (49644%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49643%num) (49518%num) ((@Econst VarOrder.T (Fuint 2) [:: true; true])) ((@Eref VarOrder.T (49644%num))) 2 3 3
 ([:: true; true]) (Store.acc (49644%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49644 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49644 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49643.
 rewrite V49644.
 reflexivity.
Qed.
Definition value_49642 (store:Store.t) : bits := if is_zero(Store.acc (49516%num) store) then value_49643 store else low 3 ([:: true; true]).
Lemma field_49642 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49642%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49642%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49642%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49642 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49643 [S49643 V49643]]:=field_49643 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 129 (49642%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49516%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (49643%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49642%num) (49516%num) ((@Econst VarOrder.T (Fuint 2) [:: true; true])) ((@Eref VarOrder.T (49643%num))) 2 3 3
 ([:: true; true]) (Store.acc (49643%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49643 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49643 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49642.
 rewrite V49643.
 reflexivity.
Qed.
Definition value_49641 (store:Store.t) : bits := if is_zero(Store.acc (49514%num) store) then value_49642 store else low 3 ([:: true; true]).
Lemma field_49641 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49641%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49641%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49641%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49641 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49642 [S49642 V49642]]:=field_49642 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 130 (49641%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49514%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (49642%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49641%num) (49514%num) ((@Econst VarOrder.T (Fuint 2) [:: true; true])) ((@Eref VarOrder.T (49642%num))) 2 3 3
 ([:: true; true]) (Store.acc (49642%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49642 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49642 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49641.
 rewrite V49642.
 reflexivity.
Qed.
Definition value_49640 (store:Store.t) : bits := if is_zero(Store.acc (49512%num) store) then value_49641 store else low 3 ([:: true; true]).
Lemma field_49640 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49640%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49640%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49640%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49640 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49641 [S49641 V49641]]:=field_49641 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 131 (49640%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49512%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (49641%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49640%num) (49512%num) ((@Econst VarOrder.T (Fuint 2) [:: true; true])) ((@Eref VarOrder.T (49641%num))) 2 3 3
 ([:: true; true]) (Store.acc (49641%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49641 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49641 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49640.
 rewrite V49641.
 reflexivity.
Qed.
Definition value_49639 (store:Store.t) : bits := if is_zero(Store.acc (49510%num) store) then value_49640 store else low 3 ([:: true]).
Lemma field_49639 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49639%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49639%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49639%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49639 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49640 [S49640 V49640]]:=field_49640 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 132 (49639%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49510%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49640%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49639%num) (49510%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (49640%num))) 1 3 3
 ([:: true]) (Store.acc (49640%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49640 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49640 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49639.
 rewrite V49640.
 reflexivity.
Qed.
Definition value_49638 (store:Store.t) : bits := if is_zero(Store.acc (49508%num) store) then value_49639 store else low 3 ([:: true]).
Lemma field_49638 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49638%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49638%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49638%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49638 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49639 [S49639 V49639]]:=field_49639 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 133 (49638%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49508%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49639%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49638%num) (49508%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (49639%num))) 1 3 3
 ([:: true]) (Store.acc (49639%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49639 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49639 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49638.
 rewrite V49639.
 reflexivity.
Qed.
Definition value_49637 (store:Store.t) : bits := if is_zero(Store.acc (49506%num) store) then value_49638 store else low 3 ([:: true]).
Lemma field_49637 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49637%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49637%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49637%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49637 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49638 [S49638 V49638]]:=field_49638 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 134 (49637%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49506%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49638%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49637%num) (49506%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (49638%num))) 1 3 3
 ([:: true]) (Store.acc (49638%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49638 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49638 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49637.
 rewrite V49638.
 reflexivity.
Qed.
Definition value_49636 (store:Store.t) : bits := if is_zero(Store.acc (49504%num) store) then value_49637 store else low 3 ([:: true]).
Lemma field_49636 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49636%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49636%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49636%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49636 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49637 [S49637 V49637]]:=field_49637 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 135 (49636%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49504%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49637%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49636%num) (49504%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (49637%num))) 1 3 3
 ([:: true]) (Store.acc (49637%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49637 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49637 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49636.
 rewrite V49637.
 reflexivity.
Qed.
Definition value_49635 (store:Store.t) : bits := if is_zero(Store.acc (49502%num) store) then value_49636 store else low 3 ([:: true]).
Lemma field_49635 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49635%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49635%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49635%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49635 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49636 [S49636 V49636]]:=field_49636 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 136 (49635%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49502%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49636%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49635%num) (49502%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (49636%num))) 1 3 3
 ([:: true]) (Store.acc (49636%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49636 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49636 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49635.
 rewrite V49636.
 reflexivity.
Qed.
Definition value_49634 (store:Store.t) : bits := if is_zero(Store.acc (49500%num) store) then value_49635 store else low 3 ([:: true]).
Lemma field_49634 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49634%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49634%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49634%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49634 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49635 [S49635 V49635]]:=field_49635 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 137 (49634%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49500%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49635%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49634%num) (49500%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (49635%num))) 1 3 3
 ([:: true]) (Store.acc (49635%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49635 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49635 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49634.
 rewrite V49635.
 reflexivity.
Qed.
Definition value_49633 (store:Store.t) : bits := if is_zero(Store.acc (49498%num) store) then value_49634 store else low 3 ([:: true]).
Lemma field_49633 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49633%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49633%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49633%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49633 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49634 [S49634 V49634]]:=field_49634 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 138 (49633%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49498%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49634%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49633%num) (49498%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (49634%num))) 1 3 3
 ([:: true]) (Store.acc (49634%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49634 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49634 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49633.
 rewrite V49634.
 reflexivity.
Qed.
Definition value_49632 (store:Store.t) : bits := if is_zero(Store.acc (49496%num) store) then value_49633 store else low 3 ([:: true]).
Lemma field_49632 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49632%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49632%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49632%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49632 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49633 [S49633 V49633]]:=field_49633 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 139 (49632%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49496%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49633%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49632%num) (49496%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (49633%num))) 1 3 3
 ([:: true]) (Store.acc (49633%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49633 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49633 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49632.
 rewrite V49633.
 reflexivity.
Qed.
Definition value_49631 (store:Store.t) : bits := if is_zero(Store.acc (49494%num) store) then value_49632 store else low 3 ([:: true]).
Lemma field_49631 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49631%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49631%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49631%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49631 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49632 [S49632 V49632]]:=field_49632 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 140 (49631%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49494%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49632%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49631%num) (49494%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (49632%num))) 1 3 3
 ([:: true]) (Store.acc (49632%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49632 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49632 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49631.
 rewrite V49632.
 reflexivity.
Qed.
Definition value_49630 (store:Store.t) : bits := if is_zero(Store.acc (49492%num) store) then value_49631 store else low 3 ([:: true]).
Lemma field_49630 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49630%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49630%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49630%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49630 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49631 [S49631 V49631]]:=field_49631 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 141 (49630%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49492%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49631%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49630%num) (49492%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (49631%num))) 1 3 3
 ([:: true]) (Store.acc (49631%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49631 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49631 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49630.
 rewrite V49631.
 reflexivity.
Qed.
Definition value_49629 (store:Store.t) : bits := if is_zero(Store.acc (49490%num) store) then value_49630 store else low 3 ([:: true]).
Lemma field_49629 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49629%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49629%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49629%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49629 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49630 [S49630 V49630]]:=field_49630 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 142 (49629%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49490%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49630%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49629%num) (49490%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (49630%num))) 1 3 3
 ([:: true]) (Store.acc (49630%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49630 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49630 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49629.
 rewrite V49630.
 reflexivity.
Qed.
Definition value_49628 (store:Store.t) : bits := if is_zero(Store.acc (49488%num) store) then value_49629 store else low 3 ([:: true]).
Lemma field_49628 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49628%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49628%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49628%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49628 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49629 [S49629 V49629]]:=field_49629 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 143 (49628%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49488%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49629%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49628%num) (49488%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (49629%num))) 1 3 3
 ([:: true]) (Store.acc (49629%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49629 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49629 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49628.
 rewrite V49629.
 reflexivity.
Qed.
Definition value_49627 (store:Store.t) : bits := if is_zero(Store.acc (49486%num) store) then value_49628 store else low 3 ([:: true]).
Lemma field_49627 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49627%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49627%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49627%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49627 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49628 [S49628 V49628]]:=field_49628 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 144 (49627%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49486%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49628%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49627%num) (49486%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (49628%num))) 1 3 3
 ([:: true]) (Store.acc (49628%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49628 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49628 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49627.
 rewrite V49628.
 reflexivity.
Qed.
Definition value_49626 (store:Store.t) : bits := if is_zero(Store.acc (49484%num) store) then value_49627 store else low 3 ([:: false; false; true]).
Lemma field_49626 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49626%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49626%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49626%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49626 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49627 [S49627 V49627]]:=field_49627 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 145 (49626%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49484%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; true]) (@Eref VarOrder.T (49627%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49626%num) (49484%num) ((@Econst VarOrder.T (Fuint 3) [:: false; false; true])) ((@Eref VarOrder.T (49627%num))) 3 3 3
 ([:: false; false; true]) (Store.acc (49627%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49627 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49627 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49626.
 rewrite V49627.
 reflexivity.
Qed.
Definition value_49625 (store:Store.t) : bits := if is_zero(Store.acc (49482%num) store) then value_49626 store else low 3 ([:: true; true]).
Lemma field_49625 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49625%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49625%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49625%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49625 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49626 [S49626 V49626]]:=field_49626 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 146 (49625%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49482%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (49626%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49625%num) (49482%num) ((@Econst VarOrder.T (Fuint 2) [:: true; true])) ((@Eref VarOrder.T (49626%num))) 2 3 3
 ([:: true; true]) (Store.acc (49626%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49626 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49626 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49625.
 rewrite V49626.
 reflexivity.
Qed.
Definition value_49624 (store:Store.t) : bits := if is_zero(Store.acc (49480%num) store) then value_49625 store else low 3 ([:: false]).
Lemma field_49624 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49624%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49624%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49624%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49624 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49625 [S49625 V49625]]:=field_49625 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 147 (49624%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49480%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49625%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49624%num) (49480%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49625%num))) 1 3 3
 ([:: false]) (Store.acc (49625%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49625 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49625 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49624.
 rewrite V49625.
 reflexivity.
Qed.
Definition value_49623 (store:Store.t) : bits := if is_zero(Store.acc (49478%num) store) then value_49624 store else low 3 ([:: false; false; true]).
Lemma field_49623 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49623%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49623%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49623%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49623 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49624 [S49624 V49624]]:=field_49624 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 148 (49623%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49478%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; true]) (@Eref VarOrder.T (49624%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49623%num) (49478%num) ((@Econst VarOrder.T (Fuint 3) [:: false; false; true])) ((@Eref VarOrder.T (49624%num))) 3 3 3
 ([:: false; false; true]) (Store.acc (49624%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49624 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49624 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49623.
 rewrite V49624.
 reflexivity.
Qed.
Definition value_49622 (store:Store.t) : bits := if is_zero(Store.acc (49476%num) store) then value_49623 store else low 3 ([:: true; true]).
Lemma field_49622 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49622%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49622%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49622%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49622 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49623 [S49623 V49623]]:=field_49623 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 149 (49622%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49476%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (49623%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49622%num) (49476%num) ((@Econst VarOrder.T (Fuint 2) [:: true; true])) ((@Eref VarOrder.T (49623%num))) 2 3 3
 ([:: true; true]) (Store.acc (49623%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49623 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49623 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49622.
 rewrite V49623.
 reflexivity.
Qed.
Definition value_49621 (store:Store.t) : bits := if is_zero(Store.acc (49474%num) store) then value_49622 store else low 3 ([:: true; true]).
Lemma field_49621 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49621%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49621%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49621%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49621 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49622 [S49622 V49622]]:=field_49622 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 150 (49621%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49474%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (49622%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49621%num) (49474%num) ((@Econst VarOrder.T (Fuint 2) [:: true; true])) ((@Eref VarOrder.T (49622%num))) 2 3 3
 ([:: true; true]) (Store.acc (49622%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49622 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49622 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49621.
 rewrite V49622.
 reflexivity.
Qed.
Definition value_49620 (store:Store.t) : bits := if is_zero(Store.acc (49472%num) store) then value_49621 store else low 3 ([:: true; true]).
Lemma field_49620 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49620%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49620%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49620%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49620 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49621 [S49621 V49621]]:=field_49621 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 151 (49620%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49472%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (49621%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49620%num) (49472%num) ((@Econst VarOrder.T (Fuint 2) [:: true; true])) ((@Eref VarOrder.T (49621%num))) 2 3 3
 ([:: true; true]) (Store.acc (49621%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49621 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49621 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49620.
 rewrite V49621.
 reflexivity.
Qed.
Definition value_49619 (store:Store.t) : bits := if is_zero(Store.acc (49470%num) store) then value_49620 store else low 3 ([:: true]).
Lemma field_49619 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49619%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49619%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49619%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49619 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49620 [S49620 V49620]]:=field_49620 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 152 (49619%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49470%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49620%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49619%num) (49470%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (49620%num))) 1 3 3
 ([:: true]) (Store.acc (49620%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49620 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49620 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49619.
 rewrite V49620.
 reflexivity.
Qed.
Definition value_49618 (store:Store.t) : bits := if is_zero(Store.acc (49468%num) store) then value_49619 store else low 3 ([:: true]).
Lemma field_49618 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49618%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49618%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49618%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49618 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49619 [S49619 V49619]]:=field_49619 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 153 (49618%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49468%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49619%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49618%num) (49468%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (49619%num))) 1 3 3
 ([:: true]) (Store.acc (49619%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49619 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49619 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49618.
 rewrite V49619.
 reflexivity.
Qed.
Definition value_49617 (store:Store.t) : bits := if is_zero(Store.acc (49466%num) store) then value_49618 store else low 3 ([:: false]).
Lemma field_49617 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49617%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49617%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49617%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49617 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49618 [S49618 V49618]]:=field_49618 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 154 (49617%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49466%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49618%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49617%num) (49466%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49618%num))) 1 3 3
 ([:: false]) (Store.acc (49618%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49618 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49618 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49617.
 rewrite V49618.
 reflexivity.
Qed.
Definition value_49616 (store:Store.t) : bits := if is_zero(Store.acc (49464%num) store) then value_49617 store else low 3 ([:: false]).
Lemma field_49616 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49616%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49616%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49616%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49616 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49617 [S49617 V49617]]:=field_49617 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 155 (49616%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49464%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49617%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49616%num) (49464%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49617%num))) 1 3 3
 ([:: false]) (Store.acc (49617%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49617 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49617 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49616.
 rewrite V49617.
 reflexivity.
Qed.
Definition value_49615 (store:Store.t) : bits := if is_zero(Store.acc (49462%num) store) then value_49616 store else low 3 ([:: true; true]).
Lemma field_49615 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49615%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49615%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49615%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49615 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49616 [S49616 V49616]]:=field_49616 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 156 (49615%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49462%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (49616%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49615%num) (49462%num) ((@Econst VarOrder.T (Fuint 2) [:: true; true])) ((@Eref VarOrder.T (49616%num))) 2 3 3
 ([:: true; true]) (Store.acc (49616%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49616 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49616 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49615.
 rewrite V49616.
 reflexivity.
Qed.
Definition value_49614 (store:Store.t) : bits := if is_zero(Store.acc (49460%num) store) then value_49615 store else low 3 ([:: false]).
Lemma field_49614 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49614%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49614%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49614%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49614 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49615 [S49615 V49615]]:=field_49615 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 157 (49614%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49460%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49615%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49614%num) (49460%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49615%num))) 1 3 3
 ([:: false]) (Store.acc (49615%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49615 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49615 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49614.
 rewrite V49615.
 reflexivity.
Qed.
Definition value_49613 (store:Store.t) : bits := if is_zero(Store.acc (49458%num) store) then value_49614 store else low 3 ([:: false]).
Lemma field_49613 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49613%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49613%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49613%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49613 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49614 [S49614 V49614]]:=field_49614 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 158 (49613%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49458%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49614%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49613%num) (49458%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49614%num))) 1 3 3
 ([:: false]) (Store.acc (49614%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49614 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49614 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49613.
 rewrite V49614.
 reflexivity.
Qed.
Definition value_49612 (store:Store.t) : bits := if is_zero(Store.acc (49456%num) store) then value_49613 store else low 3 ([:: true]).
Lemma field_49612 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49612%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49612%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49612%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49612 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49613 [S49613 V49613]]:=field_49613 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 159 (49612%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49456%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49613%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49612%num) (49456%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (49613%num))) 1 3 3
 ([:: true]) (Store.acc (49613%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49613 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49613 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49612.
 rewrite V49613.
 reflexivity.
Qed.
Definition value_49611 (store:Store.t) : bits := if is_zero(Store.acc (49454%num) store) then value_49612 store else low 3 ([:: true]).
Lemma field_49611 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49611%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49611%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49611%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49611 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49612 [S49612 V49612]]:=field_49612 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 160 (49611%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49454%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49612%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49611%num) (49454%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (49612%num))) 1 3 3
 ([:: true]) (Store.acc (49612%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49612 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49612 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49611.
 rewrite V49612.
 reflexivity.
Qed.
Definition value_49610 (store:Store.t) : bits := if is_zero(Store.acc (49452%num) store) then value_49611 store else low 3 ([:: false]).
Lemma field_49610 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49610%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49610%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49610%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49610 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49611 [S49611 V49611]]:=field_49611 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 161 (49610%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49452%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49611%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49610%num) (49452%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49611%num))) 1 3 3
 ([:: false]) (Store.acc (49611%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49611 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49611 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49610.
 rewrite V49611.
 reflexivity.
Qed.
Definition value_49609 (store:Store.t) : bits := if is_zero(Store.acc (49450%num) store) then value_49610 store else low 3 ([:: false]).
Lemma field_49609 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49609%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49609%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49609%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49609 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49610 [S49610 V49610]]:=field_49610 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 162 (49609%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49450%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49610%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49609%num) (49450%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49610%num))) 1 3 3
 ([:: false]) (Store.acc (49610%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49610 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49610 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49609.
 rewrite V49610.
 reflexivity.
Qed.
Definition value_49608 (store:Store.t) : bits := if is_zero(Store.acc (49448%num) store) then value_49609 store else low 3 ([:: false]).
Lemma field_49608 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49608%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49608%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49608%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49608 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49609 [S49609 V49609]]:=field_49609 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 163 (49608%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49448%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49609%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49608%num) (49448%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49609%num))) 1 3 3
 ([:: false]) (Store.acc (49609%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49609 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49609 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49608.
 rewrite V49609.
 reflexivity.
Qed.
Definition value_49607 (store:Store.t) : bits := if is_zero(Store.acc (49446%num) store) then value_49608 store else low 3 ([:: false]).
Lemma field_49607 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49607%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49607%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49607%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49607 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49608 [S49608 V49608]]:=field_49608 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 164 (49607%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49446%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49608%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49607%num) (49446%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49608%num))) 1 3 3
 ([:: false]) (Store.acc (49608%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49608 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49608 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49607.
 rewrite V49608.
 reflexivity.
Qed.
Definition value_49606 (store:Store.t) : bits := if is_zero(Store.acc (49444%num) store) then value_49607 store else low 3 ([:: false]).
Lemma field_49606 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49606%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49606%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49606%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49606 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49607 [S49607 V49607]]:=field_49607 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 165 (49606%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49444%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49607%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49606%num) (49444%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49607%num))) 1 3 3
 ([:: false]) (Store.acc (49607%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49607 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49607 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49606.
 rewrite V49607.
 reflexivity.
Qed.
Definition value_49605 (store:Store.t) : bits := if is_zero(Store.acc (49442%num) store) then value_49606 store else low 3 ([:: false]).
Lemma field_49605 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49605%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49605%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49605%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49605 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49606 [S49606 V49606]]:=field_49606 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 166 (49605%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49442%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49606%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49605%num) (49442%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49606%num))) 1 3 3
 ([:: false]) (Store.acc (49606%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49606 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49606 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49605.
 rewrite V49606.
 reflexivity.
Qed.
Definition value_49604 (store:Store.t) : bits := if is_zero(Store.acc (49440%num) store) then value_49605 store else low 3 ([:: false]).
Lemma field_49604 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49604%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49604%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49604%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49604 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49605 [S49605 V49605]]:=field_49605 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 167 (49604%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49440%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49605%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49604%num) (49440%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49605%num))) 1 3 3
 ([:: false]) (Store.acc (49605%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49605 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49605 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49604.
 rewrite V49605.
 reflexivity.
Qed.
Definition value_49603 (store:Store.t) : bits := if is_zero(Store.acc (49438%num) store) then value_49604 store else low 3 ([:: false]).
Lemma field_49603 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49603%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49603%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49603%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49603 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49604 [S49604 V49604]]:=field_49604 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 168 (49603%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49438%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49604%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49603%num) (49438%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49604%num))) 1 3 3
 ([:: false]) (Store.acc (49604%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49604 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49604 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49603.
 rewrite V49604.
 reflexivity.
Qed.
Definition value_49602 (store:Store.t) : bits := if is_zero(Store.acc (49436%num) store) then value_49603 store else low 3 ([:: false]).
Lemma field_49602 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49602%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49602%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49602%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49602 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49603 [S49603 V49603]]:=field_49603 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 169 (49602%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49436%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49603%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49602%num) (49436%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49603%num))) 1 3 3
 ([:: false]) (Store.acc (49603%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49603 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49603 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49602.
 rewrite V49603.
 reflexivity.
Qed.
Definition value_49601 (store:Store.t) : bits := if is_zero(Store.acc (49434%num) store) then value_49602 store else low 3 ([:: false]).
Lemma field_49601 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49601%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49601%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49601%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49601 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49602 [S49602 V49602]]:=field_49602 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 170 (49601%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49434%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49602%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49601%num) (49434%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49602%num))) 1 3 3
 ([:: false]) (Store.acc (49602%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49602 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49602 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49601.
 rewrite V49602.
 reflexivity.
Qed.
Definition value_49600 (store:Store.t) : bits := if is_zero(Store.acc (49432%num) store) then value_49601 store else low 3 ([:: false]).
Lemma field_49600 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49600%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49600%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49600%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49600 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49601 [S49601 V49601]]:=field_49601 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 171 (49600%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49432%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49601%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49600%num) (49432%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49601%num))) 1 3 3
 ([:: false]) (Store.acc (49601%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49601 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49601 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49600.
 rewrite V49601.
 reflexivity.
Qed.
Definition value_49599 (store:Store.t) : bits := if is_zero(Store.acc (49430%num) store) then value_49600 store else low 3 ([:: false]).
Lemma field_49599 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49599%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49599%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49599%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49599 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49600 [S49600 V49600]]:=field_49600 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 172 (49599%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49430%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49600%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49599%num) (49430%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49600%num))) 1 3 3
 ([:: false]) (Store.acc (49600%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49600 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49600 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49599.
 rewrite V49600.
 reflexivity.
Qed.
Definition value_49598 (store:Store.t) : bits := if is_zero(Store.acc (49428%num) store) then value_49599 store else low 3 ([:: false]).
Lemma field_49598 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49598%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49598%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49598%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49598 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49599 [S49599 V49599]]:=field_49599 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 173 (49598%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49428%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49599%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49598%num) (49428%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49599%num))) 1 3 3
 ([:: false]) (Store.acc (49599%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49599 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49599 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49598.
 rewrite V49599.
 reflexivity.
Qed.
Definition value_49597 (store:Store.t) : bits := if is_zero(Store.acc (49426%num) store) then value_49598 store else low 3 ([:: false]).
Lemma field_49597 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49597%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49597%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49597%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49597 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49598 [S49598 V49598]]:=field_49598 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 174 (49597%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49426%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49598%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49597%num) (49426%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49598%num))) 1 3 3
 ([:: false]) (Store.acc (49598%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49598 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49598 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49597.
 rewrite V49598.
 reflexivity.
Qed.
Definition value_49596 (store:Store.t) : bits := if is_zero(Store.acc (49424%num) store) then value_49597 store else low 3 ([:: false]).
Lemma field_49596 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49596%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49596%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49596%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49596 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49597 [S49597 V49597]]:=field_49597 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 175 (49596%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49424%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49597%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49596%num) (49424%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49597%num))) 1 3 3
 ([:: false]) (Store.acc (49597%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49597 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49597 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49596.
 rewrite V49597.
 reflexivity.
Qed.
Definition value_49595 (store:Store.t) : bits := if is_zero(Store.acc (49422%num) store) then value_49596 store else low 3 ([:: false]).
Lemma field_49595 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49595%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49595%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49595%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49595 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49596 [S49596 V49596]]:=field_49596 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 176 (49595%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49422%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49596%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49595%num) (49422%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49596%num))) 1 3 3
 ([:: false]) (Store.acc (49596%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49596 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49596 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49595.
 rewrite V49596.
 reflexivity.
Qed.
Definition value_49594 (store:Store.t) : bits := if is_zero(Store.acc (49420%num) store) then value_49595 store else low 3 ([:: false]).
Lemma field_49594 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49594%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49594%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49594%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49594 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49595 [S49595 V49595]]:=field_49595 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 177 (49594%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49420%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49595%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49594%num) (49420%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49595%num))) 1 3 3
 ([:: false]) (Store.acc (49595%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49595 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49595 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49594.
 rewrite V49595.
 reflexivity.
Qed.
Definition value_49593 (store:Store.t) : bits := if is_zero(Store.acc (49418%num) store) then value_49594 store else low 3 ([:: false]).
Lemma field_49593 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49593%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49593%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49593%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49593 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49594 [S49594 V49594]]:=field_49594 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 178 (49593%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49418%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49594%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49593%num) (49418%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49594%num))) 1 3 3
 ([:: false]) (Store.acc (49594%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49594 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49594 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49593.
 rewrite V49594.
 reflexivity.
Qed.
Definition value_49592 (store:Store.t) : bits := if is_zero(Store.acc (49416%num) store) then value_49593 store else low 3 ([:: false]).
Lemma field_49592 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49592%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49592%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49592%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49592 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49593 [S49593 V49593]]:=field_49593 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 179 (49592%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49416%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49593%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49592%num) (49416%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49593%num))) 1 3 3
 ([:: false]) (Store.acc (49593%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49593 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49593 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49592.
 rewrite V49593.
 reflexivity.
Qed.
Definition value_49591 (store:Store.t) : bits := if is_zero(Store.acc (49414%num) store) then value_49592 store else low 3 ([:: true]).
Lemma field_49591 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49591%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49591%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49591%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49591 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49592 [S49592 V49592]]:=field_49592 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 180 (49591%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49414%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49592%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49591%num) (49414%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (49592%num))) 1 3 3
 ([:: true]) (Store.acc (49592%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49592 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49592 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49591.
 rewrite V49592.
 reflexivity.
Qed.
Definition value_49590 (store:Store.t) : bits := if is_zero(Store.acc (49412%num) store) then value_49591 store else low 3 ([:: true]).
Lemma field_49590 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49590%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49590%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49590%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49590 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49591 [S49591 V49591]]:=field_49591 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 181 (49590%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49412%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49591%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49590%num) (49412%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (49591%num))) 1 3 3
 ([:: true]) (Store.acc (49591%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49591 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49591 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49590.
 rewrite V49591.
 reflexivity.
Qed.
Definition value_49589 (store:Store.t) : bits := if is_zero(Store.acc (49410%num) store) then value_49590 store else low 3 ([:: true]).
Lemma field_49589 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49589%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49589%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49589%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49589 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49590 [S49590 V49590]]:=field_49590 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 182 (49589%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49410%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49590%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49589%num) (49410%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (49590%num))) 1 3 3
 ([:: true]) (Store.acc (49590%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49590 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49590 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49589.
 rewrite V49590.
 reflexivity.
Qed.
Definition value_49588 (store:Store.t) : bits := if is_zero(Store.acc (49408%num) store) then value_49589 store else low 3 ([:: true]).
Lemma field_49588 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49588%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49588%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49588%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49588 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49589 [S49589 V49589]]:=field_49589 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 183 (49588%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49408%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49589%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49588%num) (49408%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (49589%num))) 1 3 3
 ([:: true]) (Store.acc (49589%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49589 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49589 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49588.
 rewrite V49589.
 reflexivity.
Qed.
Definition value_49587 (store:Store.t) : bits := if is_zero(Store.acc (49406%num) store) then value_49588 store else low 3 ([:: false]).
Lemma field_49587 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49587%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49587%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49587%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49587 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49588 [S49588 V49588]]:=field_49588 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 184 (49587%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49406%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49588%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49587%num) (49406%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49588%num))) 1 3 3
 ([:: false]) (Store.acc (49588%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49588 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49588 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49587.
 rewrite V49588.
 reflexivity.
Qed.
Definition value_49586 (store:Store.t) : bits := if is_zero(Store.acc (49404%num) store) then value_49587 store else low 3 ([:: true; true]).
Lemma field_49586 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49586%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49586%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49586%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49586 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49587 [S49587 V49587]]:=field_49587 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 185 (49586%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49404%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (49587%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49586%num) (49404%num) ((@Econst VarOrder.T (Fuint 2) [:: true; true])) ((@Eref VarOrder.T (49587%num))) 2 3 3
 ([:: true; true]) (Store.acc (49587%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49587 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49587 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49586.
 rewrite V49587.
 reflexivity.
Qed.
Definition value_49585 (store:Store.t) : bits := if is_zero(Store.acc (49402%num) store) then value_49586 store else low 3 ([:: false; true]).
Lemma field_49585 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49585%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49585%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49585%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49585 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49586 [S49586 V49586]]:=field_49586 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 186 (49585%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49402%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (49586%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49585%num) (49402%num) ((@Econst VarOrder.T (Fuint 2) [:: false; true])) ((@Eref VarOrder.T (49586%num))) 2 3 3
 ([:: false; true]) (Store.acc (49586%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49586 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49586 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49585.
 rewrite V49586.
 reflexivity.
Qed.
Definition value_49584 (store:Store.t) : bits := if is_zero(Store.acc (49400%num) store) then value_49585 store else low 3 ([:: false; true]).
Lemma field_49584 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49584%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49584%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49584%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49584 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49585 [S49585 V49585]]:=field_49585 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 187 (49584%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49400%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (49585%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49584%num) (49400%num) ((@Econst VarOrder.T (Fuint 2) [:: false; true])) ((@Eref VarOrder.T (49585%num))) 2 3 3
 ([:: false; true]) (Store.acc (49585%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49585 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49585 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49584.
 rewrite V49585.
 reflexivity.
Qed.
Definition value_49583 (store:Store.t) : bits := if is_zero(Store.acc (49398%num) store) then value_49584 store else low 3 ([:: false; true]).
Lemma field_49583 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49583%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49583%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49583%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49583 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49584 [S49584 V49584]]:=field_49584 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 188 (49583%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49398%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (49584%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49583%num) (49398%num) ((@Econst VarOrder.T (Fuint 2) [:: false; true])) ((@Eref VarOrder.T (49584%num))) 2 3 3
 ([:: false; true]) (Store.acc (49584%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49584 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49584 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49583.
 rewrite V49584.
 reflexivity.
Qed.
Definition value_49582 (store:Store.t) : bits := if is_zero(Store.acc (49396%num) store) then value_49583 store else low 3 ([:: false; true]).
Lemma field_49582 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49582%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49582%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49582%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49582 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49583 [S49583 V49583]]:=field_49583 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 189 (49582%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49396%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (49583%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49582%num) (49396%num) ((@Econst VarOrder.T (Fuint 2) [:: false; true])) ((@Eref VarOrder.T (49583%num))) 2 3 3
 ([:: false; true]) (Store.acc (49583%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49583 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49583 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49582.
 rewrite V49583.
 reflexivity.
Qed.
Definition value_49581 (store:Store.t) : bits := if is_zero(Store.acc (49394%num) store) then value_49582 store else low 3 ([:: false; true]).
Lemma field_49581 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49581%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49581%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49581%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49581 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49582 [S49582 V49582]]:=field_49582 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 190 (49581%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49394%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (49582%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49581%num) (49394%num) ((@Econst VarOrder.T (Fuint 2) [:: false; true])) ((@Eref VarOrder.T (49582%num))) 2 3 3
 ([:: false; true]) (Store.acc (49582%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49582 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49582 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49581.
 rewrite V49582.
 reflexivity.
Qed.
Definition value_49580 (store:Store.t) : bits := if is_zero(Store.acc (49392%num) store) then value_49581 store else low 3 ([:: false; true]).
Lemma field_49580 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49580%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49580%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49580%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49580 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49581 [S49581 V49581]]:=field_49581 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 191 (49580%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49392%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (49581%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49580%num) (49392%num) ((@Econst VarOrder.T (Fuint 2) [:: false; true])) ((@Eref VarOrder.T (49581%num))) 2 3 3
 ([:: false; true]) (Store.acc (49581%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49581 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49581 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49580.
 rewrite V49581.
 reflexivity.
Qed.
Definition value_49579 (store:Store.t) : bits := if is_zero(Store.acc (49390%num) store) then value_49580 store else low 3 ([:: false; true]).
Lemma field_49579 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49579%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49579%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49579%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49579 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49580 [S49580 V49580]]:=field_49580 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 192 (49579%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49390%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (49580%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49579%num) (49390%num) ((@Econst VarOrder.T (Fuint 2) [:: false; true])) ((@Eref VarOrder.T (49580%num))) 2 3 3
 ([:: false; true]) (Store.acc (49580%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49580 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49580 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49579.
 rewrite V49580.
 reflexivity.
Qed.
Definition value_49578 (store:Store.t) : bits := if is_zero(Store.acc (49388%num) store) then value_49579 store else low 3 ([:: false; true]).
Lemma field_49578 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49578%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49578%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49578%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49578 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49579 [S49579 V49579]]:=field_49579 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 193 (49578%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49388%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (49579%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49578%num) (49388%num) ((@Econst VarOrder.T (Fuint 2) [:: false; true])) ((@Eref VarOrder.T (49579%num))) 2 3 3
 ([:: false; true]) (Store.acc (49579%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49579 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49579 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49578.
 rewrite V49579.
 reflexivity.
Qed.
Definition value_49577 (store:Store.t) : bits := if is_zero(Store.acc (49386%num) store) then value_49578 store else low 3 ([:: false; true]).
Lemma field_49577 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49577%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49577%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49577%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49577 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49578 [S49578 V49578]]:=field_49578 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 194 (49577%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49386%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (49578%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49577%num) (49386%num) ((@Econst VarOrder.T (Fuint 2) [:: false; true])) ((@Eref VarOrder.T (49578%num))) 2 3 3
 ([:: false; true]) (Store.acc (49578%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49578 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49578 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49577.
 rewrite V49578.
 reflexivity.
Qed.
Definition value_49576 (store:Store.t) : bits := if is_zero(Store.acc (49384%num) store) then value_49577 store else low 3 ([:: false; true]).
Lemma field_49576 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49576%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49576%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49576%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49576 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49577 [S49577 V49577]]:=field_49577 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 195 (49576%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49384%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (49577%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49576%num) (49384%num) ((@Econst VarOrder.T (Fuint 2) [:: false; true])) ((@Eref VarOrder.T (49577%num))) 2 3 3
 ([:: false; true]) (Store.acc (49577%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49577 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49577 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49576.
 rewrite V49577.
 reflexivity.
Qed.
Definition value_49575 (store:Store.t) : bits := if is_zero(Store.acc (49382%num) store) then value_49576 store else low 3 ([:: false; true]).
Lemma field_49575 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49575%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49575%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49575%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49575 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49576 [S49576 V49576]]:=field_49576 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 196 (49575%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49382%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (49576%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49575%num) (49382%num) ((@Econst VarOrder.T (Fuint 2) [:: false; true])) ((@Eref VarOrder.T (49576%num))) 2 3 3
 ([:: false; true]) (Store.acc (49576%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49576 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49576 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49575.
 rewrite V49576.
 reflexivity.
Qed.
Definition value_49574 (store:Store.t) : bits := if is_zero(Store.acc (49380%num) store) then value_49575 store else low 3 ([:: false; true]).
Lemma field_49574 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49574%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49574%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49574%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49574 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49575 [S49575 V49575]]:=field_49575 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 197 (49574%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49380%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (49575%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49574%num) (49380%num) ((@Econst VarOrder.T (Fuint 2) [:: false; true])) ((@Eref VarOrder.T (49575%num))) 2 3 3
 ([:: false; true]) (Store.acc (49575%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49575 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49575 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49574.
 rewrite V49575.
 reflexivity.
Qed.
Definition value_49573 (store:Store.t) : bits := if is_zero(Store.acc (49378%num) store) then value_49574 store else low 3 ([:: false; true]).
Lemma field_49573 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49573%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49573%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49573%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49573 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49574 [S49574 V49574]]:=field_49574 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 198 (49573%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49378%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (49574%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49573%num) (49378%num) ((@Econst VarOrder.T (Fuint 2) [:: false; true])) ((@Eref VarOrder.T (49574%num))) 2 3 3
 ([:: false; true]) (Store.acc (49574%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49574 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49574 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49573.
 rewrite V49574.
 reflexivity.
Qed.
Definition value_49572 (store:Store.t) : bits := if is_zero(Store.acc (49376%num) store) then value_49573 store else low 3 ([:: true; true]).
Lemma field_49572 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49572%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49572%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49572%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49572 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49573 [S49573 V49573]]:=field_49573 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 199 (49572%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49376%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (49573%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49572%num) (49376%num) ((@Econst VarOrder.T (Fuint 2) [:: true; true])) ((@Eref VarOrder.T (49573%num))) 2 3 3
 ([:: true; true]) (Store.acc (49573%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49573 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49573 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49572.
 rewrite V49573.
 reflexivity.
Qed.
Definition value_49571 (store:Store.t) : bits := if is_zero(Store.acc (49374%num) store) then value_49572 store else low 3 ([:: true]).
Lemma field_49571 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49571%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49571%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49571%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49571 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49572 [S49572 V49572]]:=field_49572 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 200 (49571%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49374%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49572%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49571%num) (49374%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (49572%num))) 1 3 3
 ([:: true]) (Store.acc (49572%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49572 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49572 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49571.
 rewrite V49572.
 reflexivity.
Qed.
Definition value_49570 (store:Store.t) : bits := if is_zero(Store.acc (49372%num) store) then value_49571 store else low 3 ([:: true]).
Lemma field_49570 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49570%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49570%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49570%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49570 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49571 [S49571 V49571]]:=field_49571 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 201 (49570%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49372%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49571%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49570%num) (49372%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (49571%num))) 1 3 3
 ([:: true]) (Store.acc (49571%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49571 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49571 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49570.
 rewrite V49571.
 reflexivity.
Qed.
Definition value_49569 (store:Store.t) : bits := if is_zero(Store.acc (49370%num) store) then value_49570 store else low 3 ([:: true]).
Lemma field_49569 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49569%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49569%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49569%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49569 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49570 [S49570 V49570]]:=field_49570 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 202 (49569%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49370%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49570%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49569%num) (49370%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (49570%num))) 1 3 3
 ([:: true]) (Store.acc (49570%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49570 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49570 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49569.
 rewrite V49570.
 reflexivity.
Qed.
Definition value_49568 (store:Store.t) : bits := if is_zero(Store.acc (49368%num) store) then value_49569 store else low 3 ([:: false]).
Lemma field_49568 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49568%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49568%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49568%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49568 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49569 [S49569 V49569]]:=field_49569 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 203 (49568%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49368%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49569%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49568%num) (49368%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49569%num))) 1 3 3
 ([:: false]) (Store.acc (49569%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49569 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49569 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49568.
 rewrite V49569.
 reflexivity.
Qed.
Definition value_49567 (store:Store.t) : bits := if is_zero(Store.acc (49366%num) store) then value_49568 store else low 3 ([:: false]).
Lemma field_49567 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49567%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49567%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49567%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49567 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49568 [S49568 V49568]]:=field_49568 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 204 (49567%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49366%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49568%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49567%num) (49366%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49568%num))) 1 3 3
 ([:: false]) (Store.acc (49568%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49568 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49568 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49567.
 rewrite V49568.
 reflexivity.
Qed.
Definition value_49566 (store:Store.t) : bits := if is_zero(Store.acc (49364%num) store) then value_49567 store else low 3 ([:: false]).
Lemma field_49566 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49566%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49566%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49566%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49566 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49567 [S49567 V49567]]:=field_49567 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 205 (49566%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49364%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49567%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49566%num) (49364%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49567%num))) 1 3 3
 ([:: false]) (Store.acc (49567%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49567 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49567 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49566.
 rewrite V49567.
 reflexivity.
Qed.
Definition value_49565 (store:Store.t) : bits := if is_zero(Store.acc (49362%num) store) then value_49566 store else low 3 ([:: false]).
Lemma field_49565 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49565%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49565%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49565%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49565 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49566 [S49566 V49566]]:=field_49566 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 206 (49565%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49362%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49566%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49565%num) (49362%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49566%num))) 1 3 3
 ([:: false]) (Store.acc (49566%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49566 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49566 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49565.
 rewrite V49566.
 reflexivity.
Qed.
Definition value_49564 (store:Store.t) : bits := if is_zero(Store.acc (49360%num) store) then value_49565 store else low 3 ([:: false]).
Lemma field_49564 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49564%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49564%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49564%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49564 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49565 [S49565 V49565]]:=field_49565 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 207 (49564%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49360%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49565%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49564%num) (49360%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49565%num))) 1 3 3
 ([:: false]) (Store.acc (49565%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49565 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49565 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49564.
 rewrite V49565.
 reflexivity.
Qed.
Definition value_49563 (store:Store.t) : bits := if is_zero(Store.acc (49358%num) store) then value_49564 store else low 3 ([:: false]).
Lemma field_49563 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49563%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49563%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49563%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49563 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49564 [S49564 V49564]]:=field_49564 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 208 (49563%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49358%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49564%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49563%num) (49358%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49564%num))) 1 3 3
 ([:: false]) (Store.acc (49564%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49564 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49564 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49563.
 rewrite V49564.
 reflexivity.
Qed.
Definition value_49562 (store:Store.t) : bits := if is_zero(Store.acc (49356%num) store) then value_49563 store else low 3 ([:: false]).
Lemma field_49562 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49562%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49562%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49562%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49562 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49563 [S49563 V49563]]:=field_49563 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 209 (49562%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49356%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49563%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49562%num) (49356%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49563%num))) 1 3 3
 ([:: false]) (Store.acc (49563%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49563 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49563 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49562.
 rewrite V49563.
 reflexivity.
Qed.
Definition value_49561 (store:Store.t) : bits := if is_zero(Store.acc (49354%num) store) then value_49562 store else low 3 ([:: false]).
Lemma field_49561 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49561%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49561%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49561%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49561 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49562 [S49562 V49562]]:=field_49562 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 210 (49561%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49354%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49562%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49561%num) (49354%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49562%num))) 1 3 3
 ([:: false]) (Store.acc (49562%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49562 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49562 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49561.
 rewrite V49562.
 reflexivity.
Qed.
Definition value_49560 (store:Store.t) : bits := if is_zero(Store.acc (49352%num) store) then value_49561 store else low 3 ([:: false]).
Lemma field_49560 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49560%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49560%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49560%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49560 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49561 [S49561 V49561]]:=field_49561 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 211 (49560%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49352%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49561%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49560%num) (49352%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49561%num))) 1 3 3
 ([:: false]) (Store.acc (49561%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49561 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49561 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49560.
 rewrite V49561.
 reflexivity.
Qed.
Definition value_49559 (store:Store.t) : bits := if is_zero(Store.acc (49350%num) store) then value_49560 store else low 3 ([:: true]).
Lemma field_49559 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49559%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49559%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49559%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49559 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49560 [S49560 V49560]]:=field_49560 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 212 (49559%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49350%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49560%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49559%num) (49350%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (49560%num))) 1 3 3
 ([:: true]) (Store.acc (49560%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49560 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49560 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49559.
 rewrite V49560.
 reflexivity.
Qed.
Definition value_49558 (store:Store.t) : bits := if is_zero(Store.acc (49348%num) store) then value_49559 store else low 3 ([:: true]).
Lemma field_49558 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49558%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49558%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49558%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49558 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49559 [S49559 V49559]]:=field_49559 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 213 (49558%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49348%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49559%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49558%num) (49348%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (49559%num))) 1 3 3
 ([:: true]) (Store.acc (49559%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49559 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49559 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49558.
 rewrite V49559.
 reflexivity.
Qed.
Definition value_49557 (store:Store.t) : bits := if is_zero(Store.acc (49346%num) store) then value_49558 store else low 3 ([:: true]).
Lemma field_49557 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49557%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49557%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49557%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49557 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49558 [S49558 V49558]]:=field_49558 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 214 (49557%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49346%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49558%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49557%num) (49346%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (49558%num))) 1 3 3
 ([:: true]) (Store.acc (49558%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49558 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49558 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49557.
 rewrite V49558.
 reflexivity.
Qed.
Definition value_49556 (store:Store.t) : bits := if is_zero(Store.acc (49344%num) store) then value_49557 store else low 3 ([:: true]).
Lemma field_49556 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49556%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49556%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49556%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49556 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49557 [S49557 V49557]]:=field_49557 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 215 (49556%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49344%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49557%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49556%num) (49344%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (49557%num))) 1 3 3
 ([:: true]) (Store.acc (49557%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49557 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49557 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49556.
 rewrite V49557.
 reflexivity.
Qed.
Definition value_49555 (store:Store.t) : bits := if is_zero(Store.acc (49342%num) store) then value_49556 store else low 3 ([:: true]).
Lemma field_49555 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49555%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49555%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49555%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49555 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49556 [S49556 V49556]]:=field_49556 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 216 (49555%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49342%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49556%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49555%num) (49342%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (49556%num))) 1 3 3
 ([:: true]) (Store.acc (49556%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49556 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49556 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49555.
 rewrite V49556.
 reflexivity.
Qed.
Definition value_49554 (store:Store.t) : bits := if is_zero(Store.acc (49340%num) store) then value_49555 store else low 3 ([:: true]).
Lemma field_49554 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49554%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49554%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49554%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49554 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49555 [S49555 V49555]]:=field_49555 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 217 (49554%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49340%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49555%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49554%num) (49340%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (49555%num))) 1 3 3
 ([:: true]) (Store.acc (49555%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49555 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49555 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49554.
 rewrite V49555.
 reflexivity.
Qed.
Definition value_49553 (store:Store.t) : bits := if is_zero(Store.acc (49338%num) store) then value_49554 store else low 3 ([:: true]).
Lemma field_49553 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49553%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49553%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49553%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49553 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49554 [S49554 V49554]]:=field_49554 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 218 (49553%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49338%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49554%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49553%num) (49338%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (49554%num))) 1 3 3
 ([:: true]) (Store.acc (49554%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49554 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49554 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49553.
 rewrite V49554.
 reflexivity.
Qed.
Definition value_49552 (store:Store.t) : bits := if is_zero(Store.acc (49336%num) store) then value_49553 store else low 3 ([:: true]).
Lemma field_49552 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49552%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49552%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49552%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49552 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49553 [S49553 V49553]]:=field_49553 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 219 (49552%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49336%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (49553%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49552%num) (49336%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (49553%num))) 1 3 3
 ([:: true]) (Store.acc (49553%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49553 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49553 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49552.
 rewrite V49553.
 reflexivity.
Qed.
Definition value_49551 (store:Store.t) : bits := if is_zero(Store.acc (49334%num) store) then value_49552 store else low 3 ([:: false]).
Lemma field_49551 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49551%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49551%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49551%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49551 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49552 [S49552 V49552]]:=field_49552 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 220 (49551%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49334%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49552%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49551%num) (49334%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49552%num))) 1 3 3
 ([:: false]) (Store.acc (49552%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49552 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49552 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49551.
 rewrite V49552.
 reflexivity.
Qed.
Definition value_49550 (store:Store.t) : bits := if is_zero(Store.acc (49332%num) store) then value_49551 store else low 3 ([:: false]).
Lemma field_49550 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49550%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49550%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49550%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49550 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49551 [S49551 V49551]]:=field_49551 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 221 (49550%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49332%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49551%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49550%num) (49332%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49551%num))) 1 3 3
 ([:: false]) (Store.acc (49551%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49551 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49551 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49550.
 rewrite V49551.
 reflexivity.
Qed.
Definition value_49549 (store:Store.t) : bits := if is_zero(Store.acc (49330%num) store) then value_49550 store else low 3 ([:: false]).
Lemma field_49549 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49549%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49549%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49549%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49549 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49550 [S49550 V49550]]:=field_49550 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 222 (49549%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49330%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49550%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49549%num) (49330%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49550%num))) 1 3 3
 ([:: false]) (Store.acc (49550%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49550 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49550 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49549.
 rewrite V49550.
 reflexivity.
Qed.
Definition value_49548 (store:Store.t) : bits := if is_zero(Store.acc (49328%num) store) then value_49549 store else low 3 ([:: false]).
Lemma field_49548 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49548%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49548%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49548%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49548 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49549 [S49549 V49549]]:=field_49549 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 223 (49548%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49328%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49549%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49548%num) (49328%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49549%num))) 1 3 3
 ([:: false]) (Store.acc (49549%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49549 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49549 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49548.
 rewrite V49549.
 reflexivity.
Qed.
Definition value_49547 (store:Store.t) : bits := if is_zero(Store.acc (49326%num) store) then value_49548 store else low 3 ([:: false]).
Lemma field_49547 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49547%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49547%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49547%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49547 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49548 [S49548 V49548]]:=field_49548 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 224 (49547%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49326%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49548%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49547%num) (49326%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49548%num))) 1 3 3
 ([:: false]) (Store.acc (49548%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49548 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49548 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49547.
 rewrite V49548.
 reflexivity.
Qed.
Definition value_49546 (store:Store.t) : bits := if is_zero(Store.acc (49324%num) store) then value_49547 store else low 3 ([:: false]).
Lemma field_49546 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49546%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49546%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49546%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49546 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49547 [S49547 V49547]]:=field_49547 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 225 (49546%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49324%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49547%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49546%num) (49324%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49547%num))) 1 3 3
 ([:: false]) (Store.acc (49547%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49547 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49547 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49546.
 rewrite V49547.
 reflexivity.
Qed.
Definition value_49545 (store:Store.t) : bits := if is_zero(Store.acc (49322%num) store) then value_49546 store else low 3 ([:: false]).
Lemma field_49545 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49545%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49545%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49545%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49545 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49546 [S49546 V49546]]:=field_49546 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 226 (49545%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49322%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49546%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49545%num) (49322%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49546%num))) 1 3 3
 ([:: false]) (Store.acc (49546%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49546 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49546 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49545.
 rewrite V49546.
 reflexivity.
Qed.
Definition value_49544 (store:Store.t) : bits := if is_zero(Store.acc (49320%num) store) then value_49545 store else low 3 ([:: false]).
Lemma field_49544 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49544%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49544%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49544%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49544 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49545 [S49545 V49545]]:=field_49545 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 227 (49544%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49320%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49545%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49544%num) (49320%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49545%num))) 1 3 3
 ([:: false]) (Store.acc (49545%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49545 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49545 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49544.
 rewrite V49545.
 reflexivity.
Qed.
Definition value_49543 (store:Store.t) : bits := if is_zero(Store.acc (49318%num) store) then value_49544 store else low 3 ([:: false]).
Lemma field_49543 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49543%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49543%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49543%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49543 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49544 [S49544 V49544]]:=field_49544 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 228 (49543%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49318%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49544%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49543%num) (49318%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49544%num))) 1 3 3
 ([:: false]) (Store.acc (49544%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49544 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49544 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49543.
 rewrite V49544.
 reflexivity.
Qed.
Definition value_49542 (store:Store.t) : bits := if is_zero(Store.acc (49316%num) store) then value_49543 store else low 3 ([:: false]).
Lemma field_49542 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49542%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49542%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49542%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49542 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49543 [S49543 V49543]]:=field_49543 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 229 (49542%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49316%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49543%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49542%num) (49316%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49543%num))) 1 3 3
 ([:: false]) (Store.acc (49543%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49543 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49543 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49542.
 rewrite V49543.
 reflexivity.
Qed.
Definition value_49541 (store:Store.t) : bits := if is_zero(Store.acc (49314%num) store) then value_49542 store else low 3 ([:: false]).
Lemma field_49541 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49541%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49541%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49541%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49541 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49542 [S49542 V49542]]:=field_49542 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 230 (49541%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49314%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49542%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49541%num) (49314%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49542%num))) 1 3 3
 ([:: false]) (Store.acc (49542%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49542 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49542 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49541.
 rewrite V49542.
 reflexivity.
Qed.
Definition value_49540 (store:Store.t) : bits := if is_zero(Store.acc (49312%num) store) then value_49541 store else low 3 ([:: false]).
Lemma field_49540 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49540%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49540%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49540%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49540 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49541 [S49541 V49541]]:=field_49541 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 231 (49540%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49312%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49541%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49540%num) (49312%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49541%num))) 1 3 3
 ([:: false]) (Store.acc (49541%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49541 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49541 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49540.
 rewrite V49541.
 reflexivity.
Qed.
Definition value_49539 (store:Store.t) : bits := if is_zero(Store.acc (49310%num) store) then value_49540 store else low 3 ([:: false]).
Lemma field_49539 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49539%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49539%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49539%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49539 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49540 [S49540 V49540]]:=field_49540 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 232 (49539%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49310%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49540%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49539%num) (49310%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49540%num))) 1 3 3
 ([:: false]) (Store.acc (49540%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49540 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49540 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49539.
 rewrite V49540.
 reflexivity.
Qed.
Definition value_49538 (store:Store.t) : bits := if is_zero(Store.acc (49308%num) store) then value_49539 store else low 3 ([:: false]).
Lemma field_49538 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49538%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49538%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49538%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49538 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49539 [S49539 V49539]]:=field_49539 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 233 (49538%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49308%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49539%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49538%num) (49308%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49539%num))) 1 3 3
 ([:: false]) (Store.acc (49539%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49539 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49539 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49538.
 rewrite V49539.
 reflexivity.
Qed.
Definition value_49537 (store:Store.t) : bits := if is_zero(Store.acc (49306%num) store) then value_49538 store else low 3 ([:: false]).
Lemma field_49537 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49537%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49537%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49537%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49537 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49538 [S49538 V49538]]:=field_49538 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 234 (49537%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49306%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49538%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49537%num) (49306%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49538%num))) 1 3 3
 ([:: false]) (Store.acc (49538%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49538 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49538 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49537.
 rewrite V49538.
 reflexivity.
Qed.
Definition value_49536 (store:Store.t) : bits := if is_zero(Store.acc (49304%num) store) then value_49537 store else low 3 ([:: false]).
Lemma field_49536 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49536%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49536%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49536%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49536 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49537 [S49537 V49537]]:=field_49537 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 235 (49536%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49304%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49537%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49536%num) (49304%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49537%num))) 1 3 3
 ([:: false]) (Store.acc (49537%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49537 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49537 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49536.
 rewrite V49537.
 reflexivity.
Qed.
Definition value_49535 (store:Store.t) : bits := if is_zero(Store.acc (49302%num) store) then value_49536 store else low 3 ([:: false]).
Lemma field_49535 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49535%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49535%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49535%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49535 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49536 [S49536 V49536]]:=field_49536 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 236 (49535%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49302%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49536%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49535%num) (49302%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49536%num))) 1 3 3
 ([:: false]) (Store.acc (49536%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49536 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49536 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49535.
 rewrite V49536.
 reflexivity.
Qed.
Definition value_49534 (store:Store.t) : bits := if is_zero(Store.acc (49300%num) store) then value_49535 store else low 3 ([:: false]).
Lemma field_49534 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49534%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49534%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49534%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49534 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49535 [S49535 V49535]]:=field_49535 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 237 (49534%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49300%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49535%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49534%num) (49300%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49535%num))) 1 3 3
 ([:: false]) (Store.acc (49535%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49535 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49535 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49534.
 rewrite V49535.
 reflexivity.
Qed.
Definition value_49533 (store:Store.t) : bits := if is_zero(Store.acc (49298%num) store) then value_49534 store else low 3 ([:: false]).
Lemma field_49533 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49533%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49533%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49533%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49533 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49534 [S49534 V49534]]:=field_49534 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 238 (49533%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49298%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49534%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49533%num) (49298%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49534%num))) 1 3 3
 ([:: false]) (Store.acc (49534%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49534 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49534 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49533.
 rewrite V49534.
 reflexivity.
Qed.
Definition value_49532 (store:Store.t) : bits := if is_zero(Store.acc (49296%num) store) then value_49533 store else low 3 ([:: false]).
Lemma field_49532 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49532%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49532%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49532%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49532 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49533 [S49533 V49533]]:=field_49533 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 239 (49532%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49296%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49533%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49532%num) (49296%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49533%num))) 1 3 3
 ([:: false]) (Store.acc (49533%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49533 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49533 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49532.
 rewrite V49533.
 reflexivity.
Qed.
Definition value_49531 (store:Store.t) : bits := if is_zero(Store.acc (49294%num) store) then value_49532 store else low 3 ([:: false]).
Lemma field_49531 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49531%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49531%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49531%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49531 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49532 [S49532 V49532]]:=field_49532 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 240 (49531%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49294%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49532%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49531%num) (49294%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49532%num))) 1 3 3
 ([:: false]) (Store.acc (49532%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49532 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49532 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49531.
 rewrite V49532.
 reflexivity.
Qed.
Definition value_49530 (store:Store.t) : bits := if is_zero(Store.acc (49292%num) store) then value_49531 store else low 3 ([:: false]).
Lemma field_49530 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49530%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49530%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49530%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49530 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49531 [S49531 V49531]]:=field_49531 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 241 (49530%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49292%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49531%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49530%num) (49292%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49531%num))) 1 3 3
 ([:: false]) (Store.acc (49531%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49531 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49531 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49530.
 rewrite V49531.
 reflexivity.
Qed.
Definition value_49529 (store:Store.t) : bits := if is_zero(Store.acc (49290%num) store) then value_49530 store else low 3 ([:: false]).
Lemma field_49529 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49529%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49529%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49529%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49529 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49530 [S49530 V49530]]:=field_49530 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 242 (49529%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49290%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49530%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49529%num) (49290%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49530%num))) 1 3 3
 ([:: false]) (Store.acc (49530%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49530 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49530 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49529.
 rewrite V49530.
 reflexivity.
Qed.
Definition value_49528 (store:Store.t) : bits := if is_zero(Store.acc (49288%num) store) then value_49529 store else low 3 ([:: false]).
Lemma field_49528 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49528%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49528%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49528%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49528 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49529 [S49529 V49529]]:=field_49529 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 243 (49528%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49288%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49529%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49528%num) (49288%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49529%num))) 1 3 3
 ([:: false]) (Store.acc (49529%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49529 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49529 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49528.
 rewrite V49529.
 reflexivity.
Qed.
Definition value_49527 (store:Store.t) : bits := if is_zero(Store.acc (49286%num) store) then value_49528 store else low 3 ([:: false]).
Lemma field_49527 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49527%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49527%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49527%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49527 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49528 [S49528 V49528]]:=field_49528 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 244 (49527%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49286%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49528%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49527%num) (49286%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49528%num))) 1 3 3
 ([:: false]) (Store.acc (49528%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49528 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49528 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49527.
 rewrite V49528.
 reflexivity.
Qed.
Definition value_49526 (store:Store.t) : bits := if is_zero(Store.acc (49284%num) store) then value_49527 store else low 3 ([:: false]).
Lemma field_49526 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49526%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49526%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49526%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49526 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49527 [S49527 V49527]]:=field_49527 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 245 (49526%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49284%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49527%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49526%num) (49284%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49527%num))) 1 3 3
 ([:: false]) (Store.acc (49527%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49527 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49527 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49526.
 rewrite V49527.
 reflexivity.
Qed.
Definition value_49525 (store:Store.t) : bits := if is_zero(Store.acc (49282%num) store) then value_49526 store else low 3 ([:: false]).
Lemma field_49525 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49525%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49525%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49525%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49525 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49526 [S49526 V49526]]:=field_49526 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 246 (49525%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49282%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49526%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49525%num) (49282%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49526%num))) 1 3 3
 ([:: false]) (Store.acc (49526%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49526 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49526 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49525.
 rewrite V49526.
 reflexivity.
Qed.
Definition value_49524 (store:Store.t) : bits := if is_zero(Store.acc (49280%num) store) then value_49525 store else low 3 ([:: false]).
Lemma field_49524 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49524%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49524%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49524%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49524 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49525 [S49525 V49525]]:=field_49525 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 247 (49524%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49280%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49525%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49524%num) (49280%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49525%num))) 1 3 3
 ([:: false]) (Store.acc (49525%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49525 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49525 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49524.
 rewrite V49525.
 reflexivity.
Qed.
Definition value_49270 (store:Store.t) : bits := if is_zero(Store.acc (49278%num) store) then value_49524 store else low 3 ([:: false]).
Lemma field_49270 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49270%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49270%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49270%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49270 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49524 [S49524 V49524]]:=field_49524 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 248 (49270%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49278%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49524%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49270%num) (49278%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (49524%num))) 1 3 3
 ([:: false]) (Store.acc (49524%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49524 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49524 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49270.
 rewrite V49524.
 reflexivity.
Qed.
Definition value_48523 (store:Store.t) : bits := if is_zero(Store.acc (49271%num) store) then value_49270 store else low 3 ([:: true; true]).
Lemma field_48523 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (48523%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (48523%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (48523%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_48523 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T49270 [S49270 V49270]]:=field_49270 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 249 (48523%num) ((@Emux VarOrder.T (@Eref VarOrder.T (49271%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (49270%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (48523%num) (49271%num) ((@Econst VarOrder.T (Fuint 2) [:: true; true])) ((@Eref VarOrder.T (49270%num))) 2 3 3
 ([:: true; true]) (Store.acc (49270%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T49270 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S49270 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_48523.
 rewrite V49270.
 reflexivity.
Qed.
Print Assumptions field_48523.
End DUTFUPriorityLane1.
