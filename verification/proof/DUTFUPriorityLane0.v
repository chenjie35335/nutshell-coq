From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTFUPriorityBindings DecoderPriorityProjection ActualRegisterLane.
Module DUTFUPriorityLane0.
Definition value_51031 (store:Store.t) : bits := if is_zero(Store.acc (50908%num) store) then low 3 ([:: true; true]) else low 3 ([:: false; false; true]).
Lemma field_51031 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (51031%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (51031%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (51031%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_51031 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 0 (51031%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50908%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; true]) (@Econst VarOrder.T (Fuint 2) [:: true; true]))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (51031%num) (50908%num) ((@Econst VarOrder.T (Fuint 3) [:: false; false; true])) ((@Econst VarOrder.T (Fuint 2) [:: true; true])) 3 2 3
 ([:: false; false; true]) ([:: true; true]) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
 Logic.eq_refl Logic.eq_refl Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_51031.
 reflexivity.
Qed.
Definition value_51030 (store:Store.t) : bits := if is_zero(Store.acc (50907%num) store) then value_51031 store else low 3 ([:: true; true]).
Lemma field_51030 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (51030%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (51030%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (51030%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_51030 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T51031 [S51031 V51031]]:=field_51031 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 1 (51030%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50907%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (51031%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (51030%num) (50907%num) ((@Econst VarOrder.T (Fuint 2) [:: true; true])) ((@Eref VarOrder.T (51031%num))) 2 3 3
 ([:: true; true]) (Store.acc (51031%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T51031 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S51031 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_51030.
 rewrite V51031.
 reflexivity.
Qed.
Definition value_51029 (store:Store.t) : bits := if is_zero(Store.acc (50905%num) store) then value_51030 store else low 3 ([:: true; true]).
Lemma field_51029 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (51029%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (51029%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (51029%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_51029 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T51030 [S51030 V51030]]:=field_51030 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 2 (51029%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50905%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (51030%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (51029%num) (50905%num) ((@Econst VarOrder.T (Fuint 2) [:: true; true])) ((@Eref VarOrder.T (51030%num))) 2 3 3
 ([:: true; true]) (Store.acc (51030%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T51030 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S51030 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_51029.
 rewrite V51030.
 reflexivity.
Qed.
Definition value_51028 (store:Store.t) : bits := if is_zero(Store.acc (50903%num) store) then value_51029 store else low 3 ([:: true; true]).
Lemma field_51028 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (51028%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (51028%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (51028%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_51028 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T51029 [S51029 V51029]]:=field_51029 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 3 (51028%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50903%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (51029%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (51028%num) (50903%num) ((@Econst VarOrder.T (Fuint 2) [:: true; true])) ((@Eref VarOrder.T (51029%num))) 2 3 3
 ([:: true; true]) (Store.acc (51029%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T51029 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S51029 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_51028.
 rewrite V51029.
 reflexivity.
Qed.
Definition value_51027 (store:Store.t) : bits := if is_zero(Store.acc (50901%num) store) then value_51028 store else low 3 ([:: true; true]).
Lemma field_51027 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (51027%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (51027%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (51027%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_51027 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T51028 [S51028 V51028]]:=field_51028 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 4 (51027%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50901%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (51028%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (51027%num) (50901%num) ((@Econst VarOrder.T (Fuint 2) [:: true; true])) ((@Eref VarOrder.T (51028%num))) 2 3 3
 ([:: true; true]) (Store.acc (51028%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T51028 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S51028 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_51027.
 rewrite V51028.
 reflexivity.
Qed.
Definition value_51026 (store:Store.t) : bits := if is_zero(Store.acc (50899%num) store) then value_51027 store else low 3 ([:: true; true]).
Lemma field_51026 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (51026%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (51026%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (51026%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_51026 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T51027 [S51027 V51027]]:=field_51027 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 5 (51026%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50899%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (51027%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (51026%num) (50899%num) ((@Econst VarOrder.T (Fuint 2) [:: true; true])) ((@Eref VarOrder.T (51027%num))) 2 3 3
 ([:: true; true]) (Store.acc (51027%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T51027 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S51027 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_51026.
 rewrite V51027.
 reflexivity.
Qed.
Definition value_51025 (store:Store.t) : bits := if is_zero(Store.acc (50897%num) store) then value_51026 store else low 3 ([:: true; true]).
Lemma field_51025 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (51025%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (51025%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (51025%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_51025 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T51026 [S51026 V51026]]:=field_51026 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 6 (51025%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50897%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (51026%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (51025%num) (50897%num) ((@Econst VarOrder.T (Fuint 2) [:: true; true])) ((@Eref VarOrder.T (51026%num))) 2 3 3
 ([:: true; true]) (Store.acc (51026%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T51026 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S51026 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_51025.
 rewrite V51026.
 reflexivity.
Qed.
Definition value_51024 (store:Store.t) : bits := if is_zero(Store.acc (50895%num) store) then value_51025 store else low 3 ([:: true]).
Lemma field_51024 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (51024%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (51024%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (51024%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_51024 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T51025 [S51025 V51025]]:=field_51025 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 7 (51024%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50895%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (51025%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (51024%num) (50895%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (51025%num))) 1 3 3
 ([:: true]) (Store.acc (51025%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T51025 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S51025 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_51024.
 rewrite V51025.
 reflexivity.
Qed.
Definition value_51023 (store:Store.t) : bits := if is_zero(Store.acc (50893%num) store) then value_51024 store else low 3 ([:: true]).
Lemma field_51023 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (51023%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (51023%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (51023%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_51023 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T51024 [S51024 V51024]]:=field_51024 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 8 (51023%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50893%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (51024%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (51023%num) (50893%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (51024%num))) 1 3 3
 ([:: true]) (Store.acc (51024%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T51024 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S51024 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_51023.
 rewrite V51024.
 reflexivity.
Qed.
Definition value_51022 (store:Store.t) : bits := if is_zero(Store.acc (50891%num) store) then value_51023 store else low 3 ([:: true]).
Lemma field_51022 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (51022%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (51022%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (51022%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_51022 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T51023 [S51023 V51023]]:=field_51023 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 9 (51022%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50891%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (51023%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (51022%num) (50891%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (51023%num))) 1 3 3
 ([:: true]) (Store.acc (51023%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T51023 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S51023 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_51022.
 rewrite V51023.
 reflexivity.
Qed.
Definition value_51021 (store:Store.t) : bits := if is_zero(Store.acc (50889%num) store) then value_51022 store else low 3 ([:: true]).
Lemma field_51021 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (51021%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (51021%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (51021%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_51021 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T51022 [S51022 V51022]]:=field_51022 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 10 (51021%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50889%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (51022%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (51021%num) (50889%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (51022%num))) 1 3 3
 ([:: true]) (Store.acc (51022%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T51022 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S51022 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_51021.
 rewrite V51022.
 reflexivity.
Qed.
Definition value_51020 (store:Store.t) : bits := if is_zero(Store.acc (50887%num) store) then value_51021 store else low 3 ([:: true]).
Lemma field_51020 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (51020%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (51020%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (51020%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_51020 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T51021 [S51021 V51021]]:=field_51021 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 11 (51020%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50887%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (51021%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (51020%num) (50887%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (51021%num))) 1 3 3
 ([:: true]) (Store.acc (51021%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T51021 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S51021 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_51020.
 rewrite V51021.
 reflexivity.
Qed.
Definition value_51019 (store:Store.t) : bits := if is_zero(Store.acc (50885%num) store) then value_51020 store else low 3 ([:: true]).
Lemma field_51019 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (51019%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (51019%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (51019%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_51019 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T51020 [S51020 V51020]]:=field_51020 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 12 (51019%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50885%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (51020%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (51019%num) (50885%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (51020%num))) 1 3 3
 ([:: true]) (Store.acc (51020%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T51020 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S51020 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_51019.
 rewrite V51020.
 reflexivity.
Qed.
Definition value_51018 (store:Store.t) : bits := if is_zero(Store.acc (50883%num) store) then value_51019 store else low 3 ([:: true]).
Lemma field_51018 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (51018%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (51018%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (51018%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_51018 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T51019 [S51019 V51019]]:=field_51019 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 13 (51018%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50883%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (51019%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (51018%num) (50883%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (51019%num))) 1 3 3
 ([:: true]) (Store.acc (51019%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T51019 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S51019 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_51018.
 rewrite V51019.
 reflexivity.
Qed.
Definition value_51017 (store:Store.t) : bits := if is_zero(Store.acc (50881%num) store) then value_51018 store else low 3 ([:: true]).
Lemma field_51017 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (51017%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (51017%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (51017%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_51017 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T51018 [S51018 V51018]]:=field_51018 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 14 (51017%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50881%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (51018%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (51017%num) (50881%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (51018%num))) 1 3 3
 ([:: true]) (Store.acc (51018%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T51018 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S51018 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_51017.
 rewrite V51018.
 reflexivity.
Qed.
Definition value_51016 (store:Store.t) : bits := if is_zero(Store.acc (50879%num) store) then value_51017 store else low 3 ([:: true]).
Lemma field_51016 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (51016%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (51016%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (51016%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_51016 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T51017 [S51017 V51017]]:=field_51017 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 15 (51016%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50879%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (51017%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (51016%num) (50879%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (51017%num))) 1 3 3
 ([:: true]) (Store.acc (51017%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T51017 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S51017 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_51016.
 rewrite V51017.
 reflexivity.
Qed.
Definition value_51015 (store:Store.t) : bits := if is_zero(Store.acc (50877%num) store) then value_51016 store else low 3 ([:: true]).
Lemma field_51015 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (51015%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (51015%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (51015%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_51015 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T51016 [S51016 V51016]]:=field_51016 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 16 (51015%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50877%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (51016%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (51015%num) (50877%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (51016%num))) 1 3 3
 ([:: true]) (Store.acc (51016%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T51016 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S51016 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_51015.
 rewrite V51016.
 reflexivity.
Qed.
Definition value_51014 (store:Store.t) : bits := if is_zero(Store.acc (50875%num) store) then value_51015 store else low 3 ([:: true]).
Lemma field_51014 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (51014%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (51014%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (51014%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_51014 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T51015 [S51015 V51015]]:=field_51015 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 17 (51014%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50875%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (51015%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (51014%num) (50875%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (51015%num))) 1 3 3
 ([:: true]) (Store.acc (51015%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T51015 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S51015 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_51014.
 rewrite V51015.
 reflexivity.
Qed.
Definition value_51013 (store:Store.t) : bits := if is_zero(Store.acc (50873%num) store) then value_51014 store else low 3 ([:: true]).
Lemma field_51013 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (51013%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (51013%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (51013%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_51013 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T51014 [S51014 V51014]]:=field_51014 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 18 (51013%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50873%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (51014%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (51013%num) (50873%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (51014%num))) 1 3 3
 ([:: true]) (Store.acc (51014%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T51014 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S51014 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_51013.
 rewrite V51014.
 reflexivity.
Qed.
Definition value_51012 (store:Store.t) : bits := if is_zero(Store.acc (50871%num) store) then value_51013 store else low 3 ([:: true]).
Lemma field_51012 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (51012%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (51012%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (51012%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_51012 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T51013 [S51013 V51013]]:=field_51013 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 19 (51012%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50871%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (51013%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (51012%num) (50871%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (51013%num))) 1 3 3
 ([:: true]) (Store.acc (51013%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T51013 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S51013 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_51012.
 rewrite V51013.
 reflexivity.
Qed.
Definition value_51011 (store:Store.t) : bits := if is_zero(Store.acc (50869%num) store) then value_51012 store else low 3 ([:: false; false; true]).
Lemma field_51011 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (51011%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (51011%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (51011%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_51011 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T51012 [S51012 V51012]]:=field_51012 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 20 (51011%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50869%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; true]) (@Eref VarOrder.T (51012%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (51011%num) (50869%num) ((@Econst VarOrder.T (Fuint 3) [:: false; false; true])) ((@Eref VarOrder.T (51012%num))) 3 3 3
 ([:: false; false; true]) (Store.acc (51012%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T51012 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S51012 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_51011.
 rewrite V51012.
 reflexivity.
Qed.
Definition value_51010 (store:Store.t) : bits := if is_zero(Store.acc (50867%num) store) then value_51011 store else low 3 ([:: true; true]).
Lemma field_51010 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (51010%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (51010%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (51010%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_51010 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T51011 [S51011 V51011]]:=field_51011 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 21 (51010%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50867%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (51011%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (51010%num) (50867%num) ((@Econst VarOrder.T (Fuint 2) [:: true; true])) ((@Eref VarOrder.T (51011%num))) 2 3 3
 ([:: true; true]) (Store.acc (51011%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T51011 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S51011 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_51010.
 rewrite V51011.
 reflexivity.
Qed.
Definition value_51009 (store:Store.t) : bits := if is_zero(Store.acc (50865%num) store) then value_51010 store else low 3 ([:: false]).
Lemma field_51009 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (51009%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (51009%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (51009%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_51009 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T51010 [S51010 V51010]]:=field_51010 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 22 (51009%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50865%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (51010%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (51009%num) (50865%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (51010%num))) 1 3 3
 ([:: false]) (Store.acc (51010%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T51010 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S51010 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_51009.
 rewrite V51010.
 reflexivity.
Qed.
Definition value_51008 (store:Store.t) : bits := if is_zero(Store.acc (50863%num) store) then value_51009 store else low 3 ([:: false; false; true]).
Lemma field_51008 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (51008%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (51008%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (51008%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_51008 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T51009 [S51009 V51009]]:=field_51009 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 23 (51008%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50863%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; true]) (@Eref VarOrder.T (51009%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (51008%num) (50863%num) ((@Econst VarOrder.T (Fuint 3) [:: false; false; true])) ((@Eref VarOrder.T (51009%num))) 3 3 3
 ([:: false; false; true]) (Store.acc (51009%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T51009 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S51009 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_51008.
 rewrite V51009.
 reflexivity.
Qed.
Definition value_51007 (store:Store.t) : bits := if is_zero(Store.acc (50861%num) store) then value_51008 store else low 3 ([:: true; true]).
Lemma field_51007 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (51007%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (51007%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (51007%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_51007 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T51008 [S51008 V51008]]:=field_51008 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 24 (51007%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50861%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (51008%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (51007%num) (50861%num) ((@Econst VarOrder.T (Fuint 2) [:: true; true])) ((@Eref VarOrder.T (51008%num))) 2 3 3
 ([:: true; true]) (Store.acc (51008%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T51008 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S51008 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_51007.
 rewrite V51008.
 reflexivity.
Qed.
Definition value_51006 (store:Store.t) : bits := if is_zero(Store.acc (50859%num) store) then value_51007 store else low 3 ([:: true; true]).
Lemma field_51006 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (51006%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (51006%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (51006%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_51006 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T51007 [S51007 V51007]]:=field_51007 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 25 (51006%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50859%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (51007%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (51006%num) (50859%num) ((@Econst VarOrder.T (Fuint 2) [:: true; true])) ((@Eref VarOrder.T (51007%num))) 2 3 3
 ([:: true; true]) (Store.acc (51007%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T51007 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S51007 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_51006.
 rewrite V51007.
 reflexivity.
Qed.
Definition value_51005 (store:Store.t) : bits := if is_zero(Store.acc (50857%num) store) then value_51006 store else low 3 ([:: true; true]).
Lemma field_51005 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (51005%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (51005%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (51005%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_51005 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T51006 [S51006 V51006]]:=field_51006 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 26 (51005%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50857%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (51006%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (51005%num) (50857%num) ((@Econst VarOrder.T (Fuint 2) [:: true; true])) ((@Eref VarOrder.T (51006%num))) 2 3 3
 ([:: true; true]) (Store.acc (51006%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T51006 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S51006 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_51005.
 rewrite V51006.
 reflexivity.
Qed.
Definition value_51004 (store:Store.t) : bits := if is_zero(Store.acc (50855%num) store) then value_51005 store else low 3 ([:: true]).
Lemma field_51004 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (51004%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (51004%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (51004%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_51004 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T51005 [S51005 V51005]]:=field_51005 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 27 (51004%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50855%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (51005%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (51004%num) (50855%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (51005%num))) 1 3 3
 ([:: true]) (Store.acc (51005%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T51005 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S51005 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_51004.
 rewrite V51005.
 reflexivity.
Qed.
Definition value_51003 (store:Store.t) : bits := if is_zero(Store.acc (50853%num) store) then value_51004 store else low 3 ([:: true]).
Lemma field_51003 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (51003%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (51003%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (51003%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_51003 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T51004 [S51004 V51004]]:=field_51004 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 28 (51003%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50853%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (51004%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (51003%num) (50853%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (51004%num))) 1 3 3
 ([:: true]) (Store.acc (51004%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T51004 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S51004 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_51003.
 rewrite V51004.
 reflexivity.
Qed.
Definition value_51002 (store:Store.t) : bits := if is_zero(Store.acc (50851%num) store) then value_51003 store else low 3 ([:: false]).
Lemma field_51002 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (51002%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (51002%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (51002%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_51002 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T51003 [S51003 V51003]]:=field_51003 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 29 (51002%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50851%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (51003%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (51002%num) (50851%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (51003%num))) 1 3 3
 ([:: false]) (Store.acc (51003%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T51003 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S51003 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_51002.
 rewrite V51003.
 reflexivity.
Qed.
Definition value_51001 (store:Store.t) : bits := if is_zero(Store.acc (50849%num) store) then value_51002 store else low 3 ([:: false]).
Lemma field_51001 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (51001%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (51001%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (51001%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_51001 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T51002 [S51002 V51002]]:=field_51002 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 30 (51001%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50849%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (51002%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (51001%num) (50849%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (51002%num))) 1 3 3
 ([:: false]) (Store.acc (51002%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T51002 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S51002 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_51001.
 rewrite V51002.
 reflexivity.
Qed.
Definition value_51000 (store:Store.t) : bits := if is_zero(Store.acc (50847%num) store) then value_51001 store else low 3 ([:: true; true]).
Lemma field_51000 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (51000%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (51000%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (51000%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_51000 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T51001 [S51001 V51001]]:=field_51001 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 31 (51000%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50847%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (51001%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (51000%num) (50847%num) ((@Econst VarOrder.T (Fuint 2) [:: true; true])) ((@Eref VarOrder.T (51001%num))) 2 3 3
 ([:: true; true]) (Store.acc (51001%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T51001 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S51001 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_51000.
 rewrite V51001.
 reflexivity.
Qed.
Definition value_50999 (store:Store.t) : bits := if is_zero(Store.acc (50845%num) store) then value_51000 store else low 3 ([:: false]).
Lemma field_50999 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50999%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50999%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50999%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50999 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T51000 [S51000 V51000]]:=field_51000 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 32 (50999%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50845%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (51000%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50999%num) (50845%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (51000%num))) 1 3 3
 ([:: false]) (Store.acc (51000%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T51000 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S51000 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50999.
 rewrite V51000.
 reflexivity.
Qed.
Definition value_50998 (store:Store.t) : bits := if is_zero(Store.acc (50843%num) store) then value_50999 store else low 3 ([:: false]).
Lemma field_50998 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50998%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50998%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50998%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50998 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50999 [S50999 V50999]]:=field_50999 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 33 (50998%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50843%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50999%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50998%num) (50843%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50999%num))) 1 3 3
 ([:: false]) (Store.acc (50999%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50999 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50999 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50998.
 rewrite V50999.
 reflexivity.
Qed.
Definition value_50997 (store:Store.t) : bits := if is_zero(Store.acc (50841%num) store) then value_50998 store else low 3 ([:: true]).
Lemma field_50997 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50997%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50997%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50997%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50997 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50998 [S50998 V50998]]:=field_50998 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 34 (50997%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50841%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (50998%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50997%num) (50841%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (50998%num))) 1 3 3
 ([:: true]) (Store.acc (50998%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50998 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50998 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50997.
 rewrite V50998.
 reflexivity.
Qed.
Definition value_50996 (store:Store.t) : bits := if is_zero(Store.acc (50839%num) store) then value_50997 store else low 3 ([:: true]).
Lemma field_50996 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50996%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50996%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50996%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50996 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50997 [S50997 V50997]]:=field_50997 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 35 (50996%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50839%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (50997%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50996%num) (50839%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (50997%num))) 1 3 3
 ([:: true]) (Store.acc (50997%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50997 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50997 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50996.
 rewrite V50997.
 reflexivity.
Qed.
Definition value_50995 (store:Store.t) : bits := if is_zero(Store.acc (50837%num) store) then value_50996 store else low 3 ([:: false]).
Lemma field_50995 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50995%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50995%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50995%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50995 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50996 [S50996 V50996]]:=field_50996 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 36 (50995%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50837%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50996%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50995%num) (50837%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50996%num))) 1 3 3
 ([:: false]) (Store.acc (50996%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50996 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50996 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50995.
 rewrite V50996.
 reflexivity.
Qed.
Definition value_50994 (store:Store.t) : bits := if is_zero(Store.acc (50835%num) store) then value_50995 store else low 3 ([:: false]).
Lemma field_50994 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50994%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50994%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50994%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50994 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50995 [S50995 V50995]]:=field_50995 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 37 (50994%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50835%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50995%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50994%num) (50835%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50995%num))) 1 3 3
 ([:: false]) (Store.acc (50995%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50995 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50995 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50994.
 rewrite V50995.
 reflexivity.
Qed.
Definition value_50993 (store:Store.t) : bits := if is_zero(Store.acc (50833%num) store) then value_50994 store else low 3 ([:: false]).
Lemma field_50993 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50993%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50993%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50993%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50993 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50994 [S50994 V50994]]:=field_50994 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 38 (50993%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50833%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50994%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50993%num) (50833%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50994%num))) 1 3 3
 ([:: false]) (Store.acc (50994%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50994 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50994 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50993.
 rewrite V50994.
 reflexivity.
Qed.
Definition value_50992 (store:Store.t) : bits := if is_zero(Store.acc (50831%num) store) then value_50993 store else low 3 ([:: false]).
Lemma field_50992 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50992%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50992%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50992%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50992 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50993 [S50993 V50993]]:=field_50993 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 39 (50992%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50831%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50993%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50992%num) (50831%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50993%num))) 1 3 3
 ([:: false]) (Store.acc (50993%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50993 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50993 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50992.
 rewrite V50993.
 reflexivity.
Qed.
Definition value_50991 (store:Store.t) : bits := if is_zero(Store.acc (50829%num) store) then value_50992 store else low 3 ([:: false]).
Lemma field_50991 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50991%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50991%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50991%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50991 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50992 [S50992 V50992]]:=field_50992 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 40 (50991%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50829%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50992%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50991%num) (50829%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50992%num))) 1 3 3
 ([:: false]) (Store.acc (50992%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50992 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50992 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50991.
 rewrite V50992.
 reflexivity.
Qed.
Definition value_50990 (store:Store.t) : bits := if is_zero(Store.acc (50827%num) store) then value_50991 store else low 3 ([:: false]).
Lemma field_50990 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50990%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50990%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50990%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50990 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50991 [S50991 V50991]]:=field_50991 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 41 (50990%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50827%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50991%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50990%num) (50827%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50991%num))) 1 3 3
 ([:: false]) (Store.acc (50991%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50991 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50991 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50990.
 rewrite V50991.
 reflexivity.
Qed.
Definition value_50989 (store:Store.t) : bits := if is_zero(Store.acc (50825%num) store) then value_50990 store else low 3 ([:: false]).
Lemma field_50989 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50989%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50989%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50989%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50989 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50990 [S50990 V50990]]:=field_50990 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 42 (50989%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50825%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50990%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50989%num) (50825%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50990%num))) 1 3 3
 ([:: false]) (Store.acc (50990%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50990 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50990 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50989.
 rewrite V50990.
 reflexivity.
Qed.
Definition value_50988 (store:Store.t) : bits := if is_zero(Store.acc (50823%num) store) then value_50989 store else low 3 ([:: false]).
Lemma field_50988 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50988%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50988%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50988%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50988 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50989 [S50989 V50989]]:=field_50989 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 43 (50988%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50823%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50989%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50988%num) (50823%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50989%num))) 1 3 3
 ([:: false]) (Store.acc (50989%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50989 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50989 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50988.
 rewrite V50989.
 reflexivity.
Qed.
Definition value_50987 (store:Store.t) : bits := if is_zero(Store.acc (50821%num) store) then value_50988 store else low 3 ([:: false]).
Lemma field_50987 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50987%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50987%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50987%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50987 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50988 [S50988 V50988]]:=field_50988 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 44 (50987%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50821%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50988%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50987%num) (50821%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50988%num))) 1 3 3
 ([:: false]) (Store.acc (50988%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50988 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50988 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50987.
 rewrite V50988.
 reflexivity.
Qed.
Definition value_50986 (store:Store.t) : bits := if is_zero(Store.acc (50819%num) store) then value_50987 store else low 3 ([:: false]).
Lemma field_50986 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50986%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50986%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50986%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50986 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50987 [S50987 V50987]]:=field_50987 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 45 (50986%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50819%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50987%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50986%num) (50819%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50987%num))) 1 3 3
 ([:: false]) (Store.acc (50987%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50987 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50987 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50986.
 rewrite V50987.
 reflexivity.
Qed.
Definition value_50985 (store:Store.t) : bits := if is_zero(Store.acc (50817%num) store) then value_50986 store else low 3 ([:: false]).
Lemma field_50985 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50985%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50985%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50985%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50985 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50986 [S50986 V50986]]:=field_50986 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 46 (50985%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50817%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50986%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50985%num) (50817%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50986%num))) 1 3 3
 ([:: false]) (Store.acc (50986%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50986 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50986 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50985.
 rewrite V50986.
 reflexivity.
Qed.
Definition value_50984 (store:Store.t) : bits := if is_zero(Store.acc (50815%num) store) then value_50985 store else low 3 ([:: false]).
Lemma field_50984 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50984%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50984%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50984%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50984 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50985 [S50985 V50985]]:=field_50985 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 47 (50984%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50815%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50985%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50984%num) (50815%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50985%num))) 1 3 3
 ([:: false]) (Store.acc (50985%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50985 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50985 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50984.
 rewrite V50985.
 reflexivity.
Qed.
Definition value_50983 (store:Store.t) : bits := if is_zero(Store.acc (50813%num) store) then value_50984 store else low 3 ([:: false]).
Lemma field_50983 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50983%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50983%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50983%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50983 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50984 [S50984 V50984]]:=field_50984 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 48 (50983%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50813%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50984%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50983%num) (50813%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50984%num))) 1 3 3
 ([:: false]) (Store.acc (50984%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50984 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50984 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50983.
 rewrite V50984.
 reflexivity.
Qed.
Definition value_50982 (store:Store.t) : bits := if is_zero(Store.acc (50811%num) store) then value_50983 store else low 3 ([:: false]).
Lemma field_50982 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50982%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50982%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50982%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50982 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50983 [S50983 V50983]]:=field_50983 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 49 (50982%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50811%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50983%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50982%num) (50811%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50983%num))) 1 3 3
 ([:: false]) (Store.acc (50983%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50983 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50983 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50982.
 rewrite V50983.
 reflexivity.
Qed.
Definition value_50981 (store:Store.t) : bits := if is_zero(Store.acc (50809%num) store) then value_50982 store else low 3 ([:: false]).
Lemma field_50981 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50981%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50981%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50981%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50981 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50982 [S50982 V50982]]:=field_50982 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 50 (50981%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50809%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50982%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50981%num) (50809%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50982%num))) 1 3 3
 ([:: false]) (Store.acc (50982%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50982 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50982 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50981.
 rewrite V50982.
 reflexivity.
Qed.
Definition value_50980 (store:Store.t) : bits := if is_zero(Store.acc (50807%num) store) then value_50981 store else low 3 ([:: false]).
Lemma field_50980 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50980%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50980%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50980%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50980 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50981 [S50981 V50981]]:=field_50981 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 51 (50980%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50807%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50981%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50980%num) (50807%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50981%num))) 1 3 3
 ([:: false]) (Store.acc (50981%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50981 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50981 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50980.
 rewrite V50981.
 reflexivity.
Qed.
Definition value_50979 (store:Store.t) : bits := if is_zero(Store.acc (50805%num) store) then value_50980 store else low 3 ([:: false]).
Lemma field_50979 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50979%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50979%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50979%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50979 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50980 [S50980 V50980]]:=field_50980 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 52 (50979%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50805%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50980%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50979%num) (50805%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50980%num))) 1 3 3
 ([:: false]) (Store.acc (50980%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50980 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50980 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50979.
 rewrite V50980.
 reflexivity.
Qed.
Definition value_50978 (store:Store.t) : bits := if is_zero(Store.acc (50803%num) store) then value_50979 store else low 3 ([:: false]).
Lemma field_50978 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50978%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50978%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50978%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50978 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50979 [S50979 V50979]]:=field_50979 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 53 (50978%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50803%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50979%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50978%num) (50803%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50979%num))) 1 3 3
 ([:: false]) (Store.acc (50979%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50979 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50979 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50978.
 rewrite V50979.
 reflexivity.
Qed.
Definition value_50977 (store:Store.t) : bits := if is_zero(Store.acc (50801%num) store) then value_50978 store else low 3 ([:: false]).
Lemma field_50977 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50977%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50977%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50977%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50977 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50978 [S50978 V50978]]:=field_50978 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 54 (50977%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50801%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50978%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50977%num) (50801%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50978%num))) 1 3 3
 ([:: false]) (Store.acc (50978%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50978 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50978 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50977.
 rewrite V50978.
 reflexivity.
Qed.
Definition value_50976 (store:Store.t) : bits := if is_zero(Store.acc (50799%num) store) then value_50977 store else low 3 ([:: true]).
Lemma field_50976 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50976%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50976%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50976%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50976 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50977 [S50977 V50977]]:=field_50977 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 55 (50976%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50799%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (50977%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50976%num) (50799%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (50977%num))) 1 3 3
 ([:: true]) (Store.acc (50977%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50977 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50977 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50976.
 rewrite V50977.
 reflexivity.
Qed.
Definition value_50975 (store:Store.t) : bits := if is_zero(Store.acc (50797%num) store) then value_50976 store else low 3 ([:: true]).
Lemma field_50975 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50975%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50975%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50975%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50975 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50976 [S50976 V50976]]:=field_50976 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 56 (50975%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50797%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (50976%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50975%num) (50797%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (50976%num))) 1 3 3
 ([:: true]) (Store.acc (50976%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50976 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50976 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50975.
 rewrite V50976.
 reflexivity.
Qed.
Definition value_50974 (store:Store.t) : bits := if is_zero(Store.acc (50795%num) store) then value_50975 store else low 3 ([:: true]).
Lemma field_50974 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50974%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50974%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50974%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50974 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50975 [S50975 V50975]]:=field_50975 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 57 (50974%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50795%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (50975%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50974%num) (50795%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (50975%num))) 1 3 3
 ([:: true]) (Store.acc (50975%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50975 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50975 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50974.
 rewrite V50975.
 reflexivity.
Qed.
Definition value_50973 (store:Store.t) : bits := if is_zero(Store.acc (50793%num) store) then value_50974 store else low 3 ([:: true]).
Lemma field_50973 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50973%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50973%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50973%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50973 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50974 [S50974 V50974]]:=field_50974 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 58 (50973%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50793%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (50974%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50973%num) (50793%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (50974%num))) 1 3 3
 ([:: true]) (Store.acc (50974%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50974 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50974 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50973.
 rewrite V50974.
 reflexivity.
Qed.
Definition value_50972 (store:Store.t) : bits := if is_zero(Store.acc (50791%num) store) then value_50973 store else low 3 ([:: false]).
Lemma field_50972 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50972%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50972%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50972%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50972 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50973 [S50973 V50973]]:=field_50973 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 59 (50972%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50791%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50973%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50972%num) (50791%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50973%num))) 1 3 3
 ([:: false]) (Store.acc (50973%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50973 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50973 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50972.
 rewrite V50973.
 reflexivity.
Qed.
Definition value_50971 (store:Store.t) : bits := if is_zero(Store.acc (50789%num) store) then value_50972 store else low 3 ([:: true; true]).
Lemma field_50971 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50971%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50971%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50971%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50971 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50972 [S50972 V50972]]:=field_50972 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 60 (50971%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50789%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (50972%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50971%num) (50789%num) ((@Econst VarOrder.T (Fuint 2) [:: true; true])) ((@Eref VarOrder.T (50972%num))) 2 3 3
 ([:: true; true]) (Store.acc (50972%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50972 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50972 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50971.
 rewrite V50972.
 reflexivity.
Qed.
Definition value_50970 (store:Store.t) : bits := if is_zero(Store.acc (50787%num) store) then value_50971 store else low 3 ([:: false; true]).
Lemma field_50970 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50970%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50970%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50970%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50970 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50971 [S50971 V50971]]:=field_50971 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 61 (50970%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50787%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (50971%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50970%num) (50787%num) ((@Econst VarOrder.T (Fuint 2) [:: false; true])) ((@Eref VarOrder.T (50971%num))) 2 3 3
 ([:: false; true]) (Store.acc (50971%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50971 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50971 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50970.
 rewrite V50971.
 reflexivity.
Qed.
Definition value_50969 (store:Store.t) : bits := if is_zero(Store.acc (50785%num) store) then value_50970 store else low 3 ([:: false; true]).
Lemma field_50969 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50969%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50969%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50969%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50969 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50970 [S50970 V50970]]:=field_50970 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 62 (50969%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50785%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (50970%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50969%num) (50785%num) ((@Econst VarOrder.T (Fuint 2) [:: false; true])) ((@Eref VarOrder.T (50970%num))) 2 3 3
 ([:: false; true]) (Store.acc (50970%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50970 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50970 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50969.
 rewrite V50970.
 reflexivity.
Qed.
Definition value_50968 (store:Store.t) : bits := if is_zero(Store.acc (50783%num) store) then value_50969 store else low 3 ([:: false; true]).
Lemma field_50968 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50968%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50968%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50968%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50968 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50969 [S50969 V50969]]:=field_50969 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 63 (50968%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50783%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (50969%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50968%num) (50783%num) ((@Econst VarOrder.T (Fuint 2) [:: false; true])) ((@Eref VarOrder.T (50969%num))) 2 3 3
 ([:: false; true]) (Store.acc (50969%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50969 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50969 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50968.
 rewrite V50969.
 reflexivity.
Qed.
Definition value_50967 (store:Store.t) : bits := if is_zero(Store.acc (50781%num) store) then value_50968 store else low 3 ([:: false; true]).
Lemma field_50967 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50967%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50967%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50967%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50967 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50968 [S50968 V50968]]:=field_50968 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 64 (50967%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50781%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (50968%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50967%num) (50781%num) ((@Econst VarOrder.T (Fuint 2) [:: false; true])) ((@Eref VarOrder.T (50968%num))) 2 3 3
 ([:: false; true]) (Store.acc (50968%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50968 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50968 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50967.
 rewrite V50968.
 reflexivity.
Qed.
Definition value_50966 (store:Store.t) : bits := if is_zero(Store.acc (50779%num) store) then value_50967 store else low 3 ([:: false; true]).
Lemma field_50966 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50966%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50966%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50966%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50966 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50967 [S50967 V50967]]:=field_50967 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 65 (50966%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50779%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (50967%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50966%num) (50779%num) ((@Econst VarOrder.T (Fuint 2) [:: false; true])) ((@Eref VarOrder.T (50967%num))) 2 3 3
 ([:: false; true]) (Store.acc (50967%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50967 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50967 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50966.
 rewrite V50967.
 reflexivity.
Qed.
Definition value_50965 (store:Store.t) : bits := if is_zero(Store.acc (50777%num) store) then value_50966 store else low 3 ([:: false; true]).
Lemma field_50965 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50965%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50965%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50965%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50965 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50966 [S50966 V50966]]:=field_50966 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 66 (50965%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50777%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (50966%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50965%num) (50777%num) ((@Econst VarOrder.T (Fuint 2) [:: false; true])) ((@Eref VarOrder.T (50966%num))) 2 3 3
 ([:: false; true]) (Store.acc (50966%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50966 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50966 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50965.
 rewrite V50966.
 reflexivity.
Qed.
Definition value_50964 (store:Store.t) : bits := if is_zero(Store.acc (50775%num) store) then value_50965 store else low 3 ([:: false; true]).
Lemma field_50964 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50964%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50964%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50964%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50964 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50965 [S50965 V50965]]:=field_50965 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 67 (50964%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50775%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (50965%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50964%num) (50775%num) ((@Econst VarOrder.T (Fuint 2) [:: false; true])) ((@Eref VarOrder.T (50965%num))) 2 3 3
 ([:: false; true]) (Store.acc (50965%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50965 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50965 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50964.
 rewrite V50965.
 reflexivity.
Qed.
Definition value_50963 (store:Store.t) : bits := if is_zero(Store.acc (50773%num) store) then value_50964 store else low 3 ([:: false; true]).
Lemma field_50963 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50963%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50963%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50963%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50963 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50964 [S50964 V50964]]:=field_50964 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 68 (50963%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50773%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (50964%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50963%num) (50773%num) ((@Econst VarOrder.T (Fuint 2) [:: false; true])) ((@Eref VarOrder.T (50964%num))) 2 3 3
 ([:: false; true]) (Store.acc (50964%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50964 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50964 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50963.
 rewrite V50964.
 reflexivity.
Qed.
Definition value_50962 (store:Store.t) : bits := if is_zero(Store.acc (50771%num) store) then value_50963 store else low 3 ([:: false; true]).
Lemma field_50962 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50962%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50962%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50962%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50962 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50963 [S50963 V50963]]:=field_50963 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 69 (50962%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50771%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (50963%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50962%num) (50771%num) ((@Econst VarOrder.T (Fuint 2) [:: false; true])) ((@Eref VarOrder.T (50963%num))) 2 3 3
 ([:: false; true]) (Store.acc (50963%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50963 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50963 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50962.
 rewrite V50963.
 reflexivity.
Qed.
Definition value_50961 (store:Store.t) : bits := if is_zero(Store.acc (50769%num) store) then value_50962 store else low 3 ([:: false; true]).
Lemma field_50961 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50961%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50961%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50961%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50961 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50962 [S50962 V50962]]:=field_50962 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 70 (50961%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50769%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (50962%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50961%num) (50769%num) ((@Econst VarOrder.T (Fuint 2) [:: false; true])) ((@Eref VarOrder.T (50962%num))) 2 3 3
 ([:: false; true]) (Store.acc (50962%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50962 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50962 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50961.
 rewrite V50962.
 reflexivity.
Qed.
Definition value_50960 (store:Store.t) : bits := if is_zero(Store.acc (50767%num) store) then value_50961 store else low 3 ([:: false; true]).
Lemma field_50960 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50960%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50960%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50960%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50960 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50961 [S50961 V50961]]:=field_50961 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 71 (50960%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50767%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (50961%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50960%num) (50767%num) ((@Econst VarOrder.T (Fuint 2) [:: false; true])) ((@Eref VarOrder.T (50961%num))) 2 3 3
 ([:: false; true]) (Store.acc (50961%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50961 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50961 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50960.
 rewrite V50961.
 reflexivity.
Qed.
Definition value_50959 (store:Store.t) : bits := if is_zero(Store.acc (50765%num) store) then value_50960 store else low 3 ([:: false; true]).
Lemma field_50959 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50959%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50959%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50959%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50959 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50960 [S50960 V50960]]:=field_50960 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 72 (50959%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50765%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (50960%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50959%num) (50765%num) ((@Econst VarOrder.T (Fuint 2) [:: false; true])) ((@Eref VarOrder.T (50960%num))) 2 3 3
 ([:: false; true]) (Store.acc (50960%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50960 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50960 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50959.
 rewrite V50960.
 reflexivity.
Qed.
Definition value_50958 (store:Store.t) : bits := if is_zero(Store.acc (50763%num) store) then value_50959 store else low 3 ([:: false; true]).
Lemma field_50958 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50958%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50958%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50958%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50958 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50959 [S50959 V50959]]:=field_50959 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 73 (50958%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50763%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (50959%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50958%num) (50763%num) ((@Econst VarOrder.T (Fuint 2) [:: false; true])) ((@Eref VarOrder.T (50959%num))) 2 3 3
 ([:: false; true]) (Store.acc (50959%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50959 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50959 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50958.
 rewrite V50959.
 reflexivity.
Qed.
Definition value_50957 (store:Store.t) : bits := if is_zero(Store.acc (50761%num) store) then value_50958 store else low 3 ([:: true; true]).
Lemma field_50957 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50957%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50957%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50957%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50957 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50958 [S50958 V50958]]:=field_50958 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 74 (50957%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50761%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (50958%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50957%num) (50761%num) ((@Econst VarOrder.T (Fuint 2) [:: true; true])) ((@Eref VarOrder.T (50958%num))) 2 3 3
 ([:: true; true]) (Store.acc (50958%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50958 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50958 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50957.
 rewrite V50958.
 reflexivity.
Qed.
Definition value_50956 (store:Store.t) : bits := if is_zero(Store.acc (50759%num) store) then value_50957 store else low 3 ([:: true]).
Lemma field_50956 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50956%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50956%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50956%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50956 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50957 [S50957 V50957]]:=field_50957 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 75 (50956%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50759%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (50957%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50956%num) (50759%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (50957%num))) 1 3 3
 ([:: true]) (Store.acc (50957%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50957 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50957 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50956.
 rewrite V50957.
 reflexivity.
Qed.
Definition value_50955 (store:Store.t) : bits := if is_zero(Store.acc (50757%num) store) then value_50956 store else low 3 ([:: true]).
Lemma field_50955 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50955%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50955%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50955%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50955 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50956 [S50956 V50956]]:=field_50956 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 76 (50955%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50757%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (50956%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50955%num) (50757%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (50956%num))) 1 3 3
 ([:: true]) (Store.acc (50956%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50956 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50956 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50955.
 rewrite V50956.
 reflexivity.
Qed.
Definition value_50954 (store:Store.t) : bits := if is_zero(Store.acc (50755%num) store) then value_50955 store else low 3 ([:: true]).
Lemma field_50954 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50954%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50954%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50954%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50954 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50955 [S50955 V50955]]:=field_50955 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 77 (50954%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50755%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (50955%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50954%num) (50755%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (50955%num))) 1 3 3
 ([:: true]) (Store.acc (50955%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50955 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50955 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50954.
 rewrite V50955.
 reflexivity.
Qed.
Definition value_50953 (store:Store.t) : bits := if is_zero(Store.acc (50753%num) store) then value_50954 store else low 3 ([:: false]).
Lemma field_50953 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50953%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50953%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50953%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50953 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50954 [S50954 V50954]]:=field_50954 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 78 (50953%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50753%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50954%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50953%num) (50753%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50954%num))) 1 3 3
 ([:: false]) (Store.acc (50954%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50954 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50954 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50953.
 rewrite V50954.
 reflexivity.
Qed.
Definition value_50952 (store:Store.t) : bits := if is_zero(Store.acc (50751%num) store) then value_50953 store else low 3 ([:: false]).
Lemma field_50952 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50952%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50952%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50952%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50952 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50953 [S50953 V50953]]:=field_50953 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 79 (50952%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50751%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50953%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50952%num) (50751%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50953%num))) 1 3 3
 ([:: false]) (Store.acc (50953%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50953 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50953 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50952.
 rewrite V50953.
 reflexivity.
Qed.
Definition value_50951 (store:Store.t) : bits := if is_zero(Store.acc (50749%num) store) then value_50952 store else low 3 ([:: false]).
Lemma field_50951 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50951%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50951%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50951%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50951 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50952 [S50952 V50952]]:=field_50952 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 80 (50951%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50749%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50952%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50951%num) (50749%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50952%num))) 1 3 3
 ([:: false]) (Store.acc (50952%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50952 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50952 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50951.
 rewrite V50952.
 reflexivity.
Qed.
Definition value_50950 (store:Store.t) : bits := if is_zero(Store.acc (50747%num) store) then value_50951 store else low 3 ([:: false]).
Lemma field_50950 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50950%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50950%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50950%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50950 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50951 [S50951 V50951]]:=field_50951 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 81 (50950%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50747%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50951%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50950%num) (50747%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50951%num))) 1 3 3
 ([:: false]) (Store.acc (50951%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50951 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50951 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50950.
 rewrite V50951.
 reflexivity.
Qed.
Definition value_50949 (store:Store.t) : bits := if is_zero(Store.acc (50745%num) store) then value_50950 store else low 3 ([:: false]).
Lemma field_50949 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50949%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50949%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50949%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50949 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50950 [S50950 V50950]]:=field_50950 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 82 (50949%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50745%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50950%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50949%num) (50745%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50950%num))) 1 3 3
 ([:: false]) (Store.acc (50950%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50950 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50950 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50949.
 rewrite V50950.
 reflexivity.
Qed.
Definition value_50948 (store:Store.t) : bits := if is_zero(Store.acc (50743%num) store) then value_50949 store else low 3 ([:: false]).
Lemma field_50948 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50948%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50948%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50948%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50948 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50949 [S50949 V50949]]:=field_50949 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 83 (50948%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50743%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50949%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50948%num) (50743%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50949%num))) 1 3 3
 ([:: false]) (Store.acc (50949%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50949 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50949 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50948.
 rewrite V50949.
 reflexivity.
Qed.
Definition value_50947 (store:Store.t) : bits := if is_zero(Store.acc (50741%num) store) then value_50948 store else low 3 ([:: false]).
Lemma field_50947 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50947%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50947%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50947%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50947 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50948 [S50948 V50948]]:=field_50948 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 84 (50947%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50741%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50948%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50947%num) (50741%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50948%num))) 1 3 3
 ([:: false]) (Store.acc (50948%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50948 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50948 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50947.
 rewrite V50948.
 reflexivity.
Qed.
Definition value_50946 (store:Store.t) : bits := if is_zero(Store.acc (50739%num) store) then value_50947 store else low 3 ([:: false]).
Lemma field_50946 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50946%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50946%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50946%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50946 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50947 [S50947 V50947]]:=field_50947 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 85 (50946%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50739%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50947%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50946%num) (50739%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50947%num))) 1 3 3
 ([:: false]) (Store.acc (50947%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50947 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50947 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50946.
 rewrite V50947.
 reflexivity.
Qed.
Definition value_50945 (store:Store.t) : bits := if is_zero(Store.acc (50737%num) store) then value_50946 store else low 3 ([:: false]).
Lemma field_50945 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50945%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50945%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50945%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50945 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50946 [S50946 V50946]]:=field_50946 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 86 (50945%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50737%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50946%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50945%num) (50737%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50946%num))) 1 3 3
 ([:: false]) (Store.acc (50946%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50946 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50946 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50945.
 rewrite V50946.
 reflexivity.
Qed.
Definition value_50944 (store:Store.t) : bits := if is_zero(Store.acc (50735%num) store) then value_50945 store else low 3 ([:: true]).
Lemma field_50944 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50944%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50944%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50944%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50944 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50945 [S50945 V50945]]:=field_50945 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 87 (50944%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50735%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (50945%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50944%num) (50735%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (50945%num))) 1 3 3
 ([:: true]) (Store.acc (50945%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50945 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50945 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50944.
 rewrite V50945.
 reflexivity.
Qed.
Definition value_50943 (store:Store.t) : bits := if is_zero(Store.acc (50733%num) store) then value_50944 store else low 3 ([:: true]).
Lemma field_50943 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50943%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50943%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50943%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50943 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50944 [S50944 V50944]]:=field_50944 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 88 (50943%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50733%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (50944%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50943%num) (50733%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (50944%num))) 1 3 3
 ([:: true]) (Store.acc (50944%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50944 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50944 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50943.
 rewrite V50944.
 reflexivity.
Qed.
Definition value_50942 (store:Store.t) : bits := if is_zero(Store.acc (50731%num) store) then value_50943 store else low 3 ([:: true]).
Lemma field_50942 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50942%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50942%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50942%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50942 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50943 [S50943 V50943]]:=field_50943 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 89 (50942%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50731%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (50943%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50942%num) (50731%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (50943%num))) 1 3 3
 ([:: true]) (Store.acc (50943%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50943 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50943 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50942.
 rewrite V50943.
 reflexivity.
Qed.
Definition value_50941 (store:Store.t) : bits := if is_zero(Store.acc (50729%num) store) then value_50942 store else low 3 ([:: true]).
Lemma field_50941 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50941%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50941%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50941%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50941 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50942 [S50942 V50942]]:=field_50942 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 90 (50941%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50729%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (50942%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50941%num) (50729%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (50942%num))) 1 3 3
 ([:: true]) (Store.acc (50942%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50942 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50942 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50941.
 rewrite V50942.
 reflexivity.
Qed.
Definition value_50940 (store:Store.t) : bits := if is_zero(Store.acc (50727%num) store) then value_50941 store else low 3 ([:: true]).
Lemma field_50940 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50940%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50940%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50940%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50940 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50941 [S50941 V50941]]:=field_50941 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 91 (50940%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50727%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (50941%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50940%num) (50727%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (50941%num))) 1 3 3
 ([:: true]) (Store.acc (50941%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50941 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50941 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50940.
 rewrite V50941.
 reflexivity.
Qed.
Definition value_50939 (store:Store.t) : bits := if is_zero(Store.acc (50725%num) store) then value_50940 store else low 3 ([:: true]).
Lemma field_50939 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50939%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50939%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50939%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50939 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50940 [S50940 V50940]]:=field_50940 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 92 (50939%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50725%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (50940%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50939%num) (50725%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (50940%num))) 1 3 3
 ([:: true]) (Store.acc (50940%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50940 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50940 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50939.
 rewrite V50940.
 reflexivity.
Qed.
Definition value_50938 (store:Store.t) : bits := if is_zero(Store.acc (50723%num) store) then value_50939 store else low 3 ([:: true]).
Lemma field_50938 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50938%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50938%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50938%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50938 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50939 [S50939 V50939]]:=field_50939 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 93 (50938%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50723%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (50939%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50938%num) (50723%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (50939%num))) 1 3 3
 ([:: true]) (Store.acc (50939%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50939 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50939 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50938.
 rewrite V50939.
 reflexivity.
Qed.
Definition value_50937 (store:Store.t) : bits := if is_zero(Store.acc (50721%num) store) then value_50938 store else low 3 ([:: true]).
Lemma field_50937 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50937%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50937%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50937%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50937 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50938 [S50938 V50938]]:=field_50938 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 94 (50937%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50721%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (50938%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50937%num) (50721%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (50938%num))) 1 3 3
 ([:: true]) (Store.acc (50938%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50938 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50938 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50937.
 rewrite V50938.
 reflexivity.
Qed.
Definition value_50936 (store:Store.t) : bits := if is_zero(Store.acc (50719%num) store) then value_50937 store else low 3 ([:: false]).
Lemma field_50936 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50936%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50936 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50937 [S50937 V50937]]:=field_50937 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 95 (50936%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50719%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50937%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50936%num) (50719%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50937%num))) 1 3 3
 ([:: false]) (Store.acc (50937%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50937 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50937 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50936.
 rewrite V50937.
 reflexivity.
Qed.
Definition value_50935 (store:Store.t) : bits := if is_zero(Store.acc (50717%num) store) then value_50936 store else low 3 ([:: false]).
Lemma field_50935 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50935%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50935%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50935%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50935 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50936 [S50936 V50936]]:=field_50936 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 96 (50935%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50717%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50936%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50935%num) (50717%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50936%num))) 1 3 3
 ([:: false]) (Store.acc (50936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50936 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50936 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50935.
 rewrite V50936.
 reflexivity.
Qed.
Definition value_50934 (store:Store.t) : bits := if is_zero(Store.acc (50715%num) store) then value_50935 store else low 3 ([:: false]).
Lemma field_50934 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50934%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50934%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50934%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50934 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50935 [S50935 V50935]]:=field_50935 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 97 (50934%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50715%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50935%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50934%num) (50715%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50935%num))) 1 3 3
 ([:: false]) (Store.acc (50935%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50935 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50935 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50934.
 rewrite V50935.
 reflexivity.
Qed.
Definition value_50933 (store:Store.t) : bits := if is_zero(Store.acc (50713%num) store) then value_50934 store else low 3 ([:: false]).
Lemma field_50933 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50933%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50933%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50933%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50933 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50934 [S50934 V50934]]:=field_50934 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 98 (50933%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50713%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50934%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50933%num) (50713%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50934%num))) 1 3 3
 ([:: false]) (Store.acc (50934%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50934 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50934 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50933.
 rewrite V50934.
 reflexivity.
Qed.
Definition value_50932 (store:Store.t) : bits := if is_zero(Store.acc (50711%num) store) then value_50933 store else low 3 ([:: false]).
Lemma field_50932 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50932%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50932%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50932%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50932 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50933 [S50933 V50933]]:=field_50933 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 99 (50932%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50711%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50933%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50932%num) (50711%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50933%num))) 1 3 3
 ([:: false]) (Store.acc (50933%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50933 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50933 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50932.
 rewrite V50933.
 reflexivity.
Qed.
Definition value_50931 (store:Store.t) : bits := if is_zero(Store.acc (50709%num) store) then value_50932 store else low 3 ([:: false]).
Lemma field_50931 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50931%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50931%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50931%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50931 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50932 [S50932 V50932]]:=field_50932 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 100 (50931%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50709%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50932%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50931%num) (50709%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50932%num))) 1 3 3
 ([:: false]) (Store.acc (50932%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50932 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50932 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50931.
 rewrite V50932.
 reflexivity.
Qed.
Definition value_50930 (store:Store.t) : bits := if is_zero(Store.acc (50707%num) store) then value_50931 store else low 3 ([:: false]).
Lemma field_50930 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50930%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50930%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50930%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50930 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50931 [S50931 V50931]]:=field_50931 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 101 (50930%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50707%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50931%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50930%num) (50707%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50931%num))) 1 3 3
 ([:: false]) (Store.acc (50931%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50931 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50931 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50930.
 rewrite V50931.
 reflexivity.
Qed.
Definition value_50929 (store:Store.t) : bits := if is_zero(Store.acc (50705%num) store) then value_50930 store else low 3 ([:: false]).
Lemma field_50929 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50929%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50929%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50929%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50929 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50930 [S50930 V50930]]:=field_50930 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 102 (50929%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50705%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50930%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50929%num) (50705%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50930%num))) 1 3 3
 ([:: false]) (Store.acc (50930%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50930 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50930 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50929.
 rewrite V50930.
 reflexivity.
Qed.
Definition value_50928 (store:Store.t) : bits := if is_zero(Store.acc (50703%num) store) then value_50929 store else low 3 ([:: false]).
Lemma field_50928 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50928%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50928%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50928%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50928 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50929 [S50929 V50929]]:=field_50929 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 103 (50928%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50703%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50929%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50928%num) (50703%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50929%num))) 1 3 3
 ([:: false]) (Store.acc (50929%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50929 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50929 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50928.
 rewrite V50929.
 reflexivity.
Qed.
Definition value_50927 (store:Store.t) : bits := if is_zero(Store.acc (50701%num) store) then value_50928 store else low 3 ([:: false]).
Lemma field_50927 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50927%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50927%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50927%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50927 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50928 [S50928 V50928]]:=field_50928 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 104 (50927%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50701%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50928%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50927%num) (50701%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50928%num))) 1 3 3
 ([:: false]) (Store.acc (50928%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50928 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50928 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50927.
 rewrite V50928.
 reflexivity.
Qed.
Definition value_50926 (store:Store.t) : bits := if is_zero(Store.acc (50699%num) store) then value_50927 store else low 3 ([:: false]).
Lemma field_50926 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50926%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50926%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50926%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50926 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50927 [S50927 V50927]]:=field_50927 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 105 (50926%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50699%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50927%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50926%num) (50699%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50927%num))) 1 3 3
 ([:: false]) (Store.acc (50927%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50927 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50927 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50926.
 rewrite V50927.
 reflexivity.
Qed.
Definition value_50925 (store:Store.t) : bits := if is_zero(Store.acc (50697%num) store) then value_50926 store else low 3 ([:: false]).
Lemma field_50925 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50925%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50925%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50925%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50925 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50926 [S50926 V50926]]:=field_50926 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 106 (50925%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50697%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50926%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50925%num) (50697%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50926%num))) 1 3 3
 ([:: false]) (Store.acc (50926%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50926 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50926 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50925.
 rewrite V50926.
 reflexivity.
Qed.
Definition value_50924 (store:Store.t) : bits := if is_zero(Store.acc (50695%num) store) then value_50925 store else low 3 ([:: false]).
Lemma field_50924 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50924%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50924%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50924%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50924 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50925 [S50925 V50925]]:=field_50925 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 107 (50924%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50695%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50925%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50924%num) (50695%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50925%num))) 1 3 3
 ([:: false]) (Store.acc (50925%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50925 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50925 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50924.
 rewrite V50925.
 reflexivity.
Qed.
Definition value_50923 (store:Store.t) : bits := if is_zero(Store.acc (50693%num) store) then value_50924 store else low 3 ([:: false]).
Lemma field_50923 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50923%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50923%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50923%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50923 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50924 [S50924 V50924]]:=field_50924 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 108 (50923%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50693%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50924%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50923%num) (50693%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50924%num))) 1 3 3
 ([:: false]) (Store.acc (50924%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50924 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50924 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50923.
 rewrite V50924.
 reflexivity.
Qed.
Definition value_50922 (store:Store.t) : bits := if is_zero(Store.acc (50691%num) store) then value_50923 store else low 3 ([:: false]).
Lemma field_50922 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50922%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50922%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50922%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50922 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50923 [S50923 V50923]]:=field_50923 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 109 (50922%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50691%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50923%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50922%num) (50691%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50923%num))) 1 3 3
 ([:: false]) (Store.acc (50923%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50923 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50923 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50922.
 rewrite V50923.
 reflexivity.
Qed.
Definition value_50921 (store:Store.t) : bits := if is_zero(Store.acc (50689%num) store) then value_50922 store else low 3 ([:: false]).
Lemma field_50921 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50921%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50921%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50921%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50921 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50922 [S50922 V50922]]:=field_50922 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 110 (50921%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50689%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50922%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50921%num) (50689%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50922%num))) 1 3 3
 ([:: false]) (Store.acc (50922%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50922 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50922 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50921.
 rewrite V50922.
 reflexivity.
Qed.
Definition value_50920 (store:Store.t) : bits := if is_zero(Store.acc (50687%num) store) then value_50921 store else low 3 ([:: false]).
Lemma field_50920 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50920%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50920%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50920%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50920 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50921 [S50921 V50921]]:=field_50921 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 111 (50920%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50687%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50921%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50920%num) (50687%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50921%num))) 1 3 3
 ([:: false]) (Store.acc (50921%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50921 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50921 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50920.
 rewrite V50921.
 reflexivity.
Qed.
Definition value_50919 (store:Store.t) : bits := if is_zero(Store.acc (50685%num) store) then value_50920 store else low 3 ([:: false]).
Lemma field_50919 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50919%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50919%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50919%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50919 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50920 [S50920 V50920]]:=field_50920 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 112 (50919%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50685%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50920%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50919%num) (50685%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50920%num))) 1 3 3
 ([:: false]) (Store.acc (50920%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50920 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50920 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50919.
 rewrite V50920.
 reflexivity.
Qed.
Definition value_50918 (store:Store.t) : bits := if is_zero(Store.acc (50683%num) store) then value_50919 store else low 3 ([:: false]).
Lemma field_50918 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50918%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50918%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50918%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50918 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50919 [S50919 V50919]]:=field_50919 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 113 (50918%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50683%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50919%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50918%num) (50683%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50919%num))) 1 3 3
 ([:: false]) (Store.acc (50919%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50919 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50919 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50918.
 rewrite V50919.
 reflexivity.
Qed.
Definition value_50917 (store:Store.t) : bits := if is_zero(Store.acc (50681%num) store) then value_50918 store else low 3 ([:: false]).
Lemma field_50917 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50917%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50917%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50917%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50917 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50918 [S50918 V50918]]:=field_50918 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 114 (50917%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50681%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50918%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50917%num) (50681%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50918%num))) 1 3 3
 ([:: false]) (Store.acc (50918%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50918 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50918 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50917.
 rewrite V50918.
 reflexivity.
Qed.
Definition value_50916 (store:Store.t) : bits := if is_zero(Store.acc (50679%num) store) then value_50917 store else low 3 ([:: false]).
Lemma field_50916 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50916%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50916%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50916%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50916 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50917 [S50917 V50917]]:=field_50917 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 115 (50916%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50679%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50917%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50916%num) (50679%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50917%num))) 1 3 3
 ([:: false]) (Store.acc (50917%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50917 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50917 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50916.
 rewrite V50917.
 reflexivity.
Qed.
Definition value_50915 (store:Store.t) : bits := if is_zero(Store.acc (50677%num) store) then value_50916 store else low 3 ([:: false]).
Lemma field_50915 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50915%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50915%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50915%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50915 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50916 [S50916 V50916]]:=field_50916 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 116 (50915%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50677%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50916%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50915%num) (50677%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50916%num))) 1 3 3
 ([:: false]) (Store.acc (50916%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50916 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50916 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50915.
 rewrite V50916.
 reflexivity.
Qed.
Definition value_50914 (store:Store.t) : bits := if is_zero(Store.acc (50675%num) store) then value_50915 store else low 3 ([:: false]).
Lemma field_50914 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50914%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50914%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50914%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50914 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50915 [S50915 V50915]]:=field_50915 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 117 (50914%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50675%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50915%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50914%num) (50675%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50915%num))) 1 3 3
 ([:: false]) (Store.acc (50915%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50915 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50915 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50914.
 rewrite V50915.
 reflexivity.
Qed.
Definition value_50913 (store:Store.t) : bits := if is_zero(Store.acc (50673%num) store) then value_50914 store else low 3 ([:: false]).
Lemma field_50913 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50913%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50913%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50913%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50913 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50914 [S50914 V50914]]:=field_50914 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 118 (50913%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50673%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50914%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50913%num) (50673%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50914%num))) 1 3 3
 ([:: false]) (Store.acc (50914%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50914 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50914 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50913.
 rewrite V50914.
 reflexivity.
Qed.
Definition value_50912 (store:Store.t) : bits := if is_zero(Store.acc (50671%num) store) then value_50913 store else low 3 ([:: false]).
Lemma field_50912 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50912%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50912%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50912%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50912 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50913 [S50913 V50913]]:=field_50913 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 119 (50912%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50671%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50913%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50912%num) (50671%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50913%num))) 1 3 3
 ([:: false]) (Store.acc (50913%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50913 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50913 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50912.
 rewrite V50913.
 reflexivity.
Qed.
Definition value_50911 (store:Store.t) : bits := if is_zero(Store.acc (50669%num) store) then value_50912 store else low 3 ([:: false]).
Lemma field_50911 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50911%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50911%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50911%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50911 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50912 [S50912 V50912]]:=field_50912 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 120 (50911%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50669%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50912%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50911%num) (50669%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50912%num))) 1 3 3
 ([:: false]) (Store.acc (50912%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50912 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50912 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50911.
 rewrite V50912.
 reflexivity.
Qed.
Definition value_50910 (store:Store.t) : bits := if is_zero(Store.acc (50667%num) store) then value_50911 store else low 3 ([:: false]).
Lemma field_50910 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50910%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50910%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50910%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50910 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50911 [S50911 V50911]]:=field_50911 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 121 (50910%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50667%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50911%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50910%num) (50667%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50911%num))) 1 3 3
 ([:: false]) (Store.acc (50911%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50911 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50911 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50910.
 rewrite V50911.
 reflexivity.
Qed.
Definition value_50909 (store:Store.t) : bits := if is_zero(Store.acc (50665%num) store) then value_50910 store else low 3 ([:: false]).
Lemma field_50909 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50909%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50909%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50909%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50909 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50910 [S50910 V50910]]:=field_50910 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 122 (50909%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50665%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50910%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50909%num) (50665%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50910%num))) 1 3 3
 ([:: false]) (Store.acc (50910%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50910 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50910 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50909.
 rewrite V50910.
 reflexivity.
Qed.
Definition value_50655 (store:Store.t) : bits := if is_zero(Store.acc (50663%num) store) then value_50909 store else low 3 ([:: false]).
Lemma field_50655 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50655%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (50655%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (50655%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_50655 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50909 [S50909 V50909]]:=field_50909 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 123 (50655%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50663%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50909%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (50655%num) (50663%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) ((@Eref VarOrder.T (50909%num))) 1 3 3
 ([:: false]) (Store.acc (50909%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50909 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50909 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_50655.
 rewrite V50909.
 reflexivity.
Qed.
Definition value_49909 (store:Store.t) : bits := if is_zero(Store.acc (50656%num) store) then value_50655 store else low 3 ([:: true; true]).
Lemma field_49909 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49909%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc (49909%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 low 3(Store.acc (49909%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_49909 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T50655 [S50655 V50655]]:=field_50655 view.
 have Node:=DUTFUPriorityBindings.DUTFUPriorityBindings.node_by_index view 124 (49909%num) ((@Emux VarOrder.T (@Eref VarOrder.T (50656%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (50655%num)))) Logic.eq_refl Logic.eq_refl.
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (49909%num) (50656%num) ((@Econst VarOrder.T (Fuint 2) [:: true; true])) ((@Eref VarOrder.T (50655%num))) 2 3 3
 ([:: true; true]) (Store.acc (50655%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 3 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl T50655 Logic.eq_refl Logic.eq_refl
 Logic.eq_refl S50655 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size.
 rewrite Norm. unfold value_49909.
 rewrite V50655.
 reflexivity.
Qed.
Print Assumptions field_49909.
End DUTFUPriorityLane0.
