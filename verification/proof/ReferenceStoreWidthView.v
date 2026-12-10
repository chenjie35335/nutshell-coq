From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ReferenceMemoryWidthBindings ScalarNodeProjection DecoderPriorityProjection ActualRegisterLane.
Module ReferenceStoreWidthView.
Definition legal_widths : seq bits := [::from_nat 7 0;from_nat 7 8;from_nat 7 16;from_nat 7 32;from_nat 7 64].
Definition value_14682 (store:Store.t) : bits := low 7 ([:: false; false; false; false; false; false; false]).
Lemma field_14682 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (14682%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (14682%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (14682%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_14682(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14682%num) ((@Econst VarOrder.T (Fuint 7) [:: false; false; false; false; false; false; false])) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 0 Logic.eq_refl).
 have [Typ Value]:=ScalarNodeProjection.ScalarNodeProjection.constant_node choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (14682%num) 7 ([:: false; false; false; false; false; false; false]) Logic.eq_refl Node.
 split; first exact Typ. split; [rewrite Value; reflexivity|].
 rewrite Value. reflexivity.
Qed.
Definition value_30548 (store:Store.t) : bits := if is_zero(Store.acc (30795%num) store) then value_14682 store else low 7 ([:: false; false; false; true]).
Lemma field_30548 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (30548%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (30548%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (30548%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_30548(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T14682 [S14682 V14682]]:=field_14682 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (30548%num) ((@Emux VarOrder.T (@Eref VarOrder.T (30795%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]) (@Eref VarOrder.T (14682%num)))) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 1 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (30548%num) (30795%num) ((@Econst VarOrder.T (Fuint 4) [:: false; false; false; true])) ((@Eref VarOrder.T (14682%num))) 4 7 7 ([:: false; false; false; true]) (Store.acc (14682%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 7
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T14682 Logic.eq_refl Logic.eq_refl Logic.eq_refl S14682 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_30548.
 rewrite V14682.
 reflexivity.
Qed.
Definition value_30549 (store:Store.t) : bits := if is_zero(Store.acc (30587%num) store) then value_30548 store else low 7 ([:: false; false; false; false; true]).
Lemma field_30549 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (30549%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (30549%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (30549%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_30549(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T30548 [S30548 V30548]]:=field_30548 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (30549%num) ((@Emux VarOrder.T (@Eref VarOrder.T (30587%num)) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true]) (@Eref VarOrder.T (30548%num)))) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 2 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (30549%num) (30587%num) ((@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true])) ((@Eref VarOrder.T (30548%num))) 5 7 7 ([:: false; false; false; false; true]) (Store.acc (30548%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 7
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T30548 Logic.eq_refl Logic.eq_refl Logic.eq_refl S30548 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_30549.
 rewrite V30548.
 reflexivity.
Qed.
Definition value_30299 (store:Store.t) : bits := if is_zero(Store.acc (30547%num) store) then value_30548 store else value_30549 store.
Lemma field_30299 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (30299%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (30299%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (30299%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_30299(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T30549 [S30549 V30549]]:=field_30549 view.
 have [T30548 [S30548 V30548]]:=field_30548 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (30299%num) ((@Emux VarOrder.T (@Eref VarOrder.T (30547%num)) (@Eref VarOrder.T (30549%num)) (@Eref VarOrder.T (30548%num)))) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 3 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (30299%num) (30547%num) ((@Eref VarOrder.T (30549%num))) ((@Eref VarOrder.T (30548%num))) 7 7 7 (Store.acc (30549%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc (30548%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 7
 Logic.eq_refl Logic.eq_refl T30549 T30548 Logic.eq_refl Logic.eq_refl S30549 S30548 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_30299.
 rewrite V30549 V30548.
 reflexivity.
Qed.
Definition value_30300 (store:Store.t) : bits := if is_zero(Store.acc (30338%num) store) then value_30299 store else low 7 ([:: false; false; false; false; false; true]).
Lemma field_30300 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (30300%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (30300%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (30300%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_30300(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T30299 [S30299 V30299]]:=field_30299 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (30300%num) ((@Emux VarOrder.T (@Eref VarOrder.T (30338%num)) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true]) (@Eref VarOrder.T (30299%num)))) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 4 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (30300%num) (30338%num) ((@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true])) ((@Eref VarOrder.T (30299%num))) 6 7 7 ([:: false; false; false; false; false; true]) (Store.acc (30299%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 7
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T30299 Logic.eq_refl Logic.eq_refl Logic.eq_refl S30299 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_30300.
 rewrite V30299.
 reflexivity.
Qed.
Definition value_28099 (store:Store.t) : bits := if is_zero(Store.acc (30298%num) store) then value_30299 store else value_30300 store.
Lemma field_28099 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (28099%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (28099%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (28099%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_28099(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T30300 [S30300 V30300]]:=field_30300 view.
 have [T30299 [S30299 V30299]]:=field_30299 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (28099%num) ((@Emux VarOrder.T (@Eref VarOrder.T (30298%num)) (@Eref VarOrder.T (30300%num)) (@Eref VarOrder.T (30299%num)))) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 5 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (28099%num) (30298%num) ((@Eref VarOrder.T (30300%num))) ((@Eref VarOrder.T (30299%num))) 7 7 7 (Store.acc (30300%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc (30299%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 7
 Logic.eq_refl Logic.eq_refl T30300 T30299 Logic.eq_refl Logic.eq_refl S30300 S30299 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_28099.
 rewrite V30300 V30299.
 reflexivity.
Qed.
Definition value_28100 (store:Store.t) : bits := if is_zero(Store.acc (28138%num) store) then value_28099 store else low 7 ([:: false; false; false; false; false; false; true]).
Lemma field_28100 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (28100%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (28100%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (28100%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_28100(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T28099 [S28099 V28099]]:=field_28099 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (28100%num) ((@Emux VarOrder.T (@Eref VarOrder.T (28138%num)) (@Econst VarOrder.T (Fuint 7) [:: false; false; false; false; false; false; true]) (@Eref VarOrder.T (28099%num)))) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 6 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (28100%num) (28138%num) ((@Econst VarOrder.T (Fuint 7) [:: false; false; false; false; false; false; true])) ((@Eref VarOrder.T (28099%num))) 7 7 7 ([:: false; false; false; false; false; false; true]) (Store.acc (28099%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 7
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T28099 Logic.eq_refl Logic.eq_refl Logic.eq_refl S28099 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_28100.
 rewrite V28099.
 reflexivity.
Qed.
Definition value_27563 (store:Store.t) : bits := if is_zero(Store.acc (28098%num) store) then value_28099 store else value_28100 store.
Lemma field_27563 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (27563%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (27563%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (27563%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_27563(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T28100 [S28100 V28100]]:=field_28100 view.
 have [T28099 [S28099 V28099]]:=field_28099 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (27563%num) ((@Emux VarOrder.T (@Eref VarOrder.T (28098%num)) (@Eref VarOrder.T (28100%num)) (@Eref VarOrder.T (28099%num)))) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 7 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (27563%num) (28098%num) ((@Eref VarOrder.T (28100%num))) ((@Eref VarOrder.T (28099%num))) 7 7 7 (Store.acc (28100%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc (28099%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 7
 Logic.eq_refl Logic.eq_refl T28100 T28099 Logic.eq_refl Logic.eq_refl S28100 S28099 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_27563.
 rewrite V28100 V28099.
 reflexivity.
Qed.
Definition value_26846 (store:Store.t) : bits := if is_zero(Store.acc (27562%num) store) then value_27563 store else low 7 ([:: false; false; false; false; false; true]).
Lemma field_26846 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (26846%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (26846%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (26846%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_26846(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T27563 [S27563 V27563]]:=field_27563 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (26846%num) ((@Emux VarOrder.T (@Eref VarOrder.T (27562%num)) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true]) (@Eref VarOrder.T (27563%num)))) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 8 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (26846%num) (27562%num) ((@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true])) ((@Eref VarOrder.T (27563%num))) 6 7 7 ([:: false; false; false; false; false; true]) (Store.acc (27563%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 7
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T27563 Logic.eq_refl Logic.eq_refl Logic.eq_refl S27563 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_26846.
 rewrite V27563.
 reflexivity.
Qed.
Definition value_24550 (store:Store.t) : bits := if is_zero(Store.acc (26844%num) store) then value_26846 store else low 7 ([:: false; false; false; false; false; true]).
Lemma field_24550 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (24550%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (24550%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (24550%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_24550(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T26846 [S26846 V26846]]:=field_26846 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (24550%num) ((@Emux VarOrder.T (@Eref VarOrder.T (26844%num)) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true]) (@Eref VarOrder.T (26846%num)))) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 9 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (24550%num) (26844%num) ((@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true])) ((@Eref VarOrder.T (26846%num))) 6 7 7 ([:: false; false; false; false; false; true]) (Store.acc (26846%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 7
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T26846 Logic.eq_refl Logic.eq_refl Logic.eq_refl S26846 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_24550.
 rewrite V26846.
 reflexivity.
Qed.
Definition value_23907 (store:Store.t) : bits := if is_zero(Store.acc (24549%num) store) then value_24550 store else low 7 ([:: false; false; false; false; false; false; true]).
Lemma field_23907 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (23907%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (23907%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (23907%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_23907(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T24550 [S24550 V24550]]:=field_24550 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (23907%num) ((@Emux VarOrder.T (@Eref VarOrder.T (24549%num)) (@Econst VarOrder.T (Fuint 7) [:: false; false; false; false; false; false; true]) (@Eref VarOrder.T (24550%num)))) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 10 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (23907%num) (24549%num) ((@Econst VarOrder.T (Fuint 7) [:: false; false; false; false; false; false; true])) ((@Eref VarOrder.T (24550%num))) 7 7 7 ([:: false; false; false; false; false; false; true]) (Store.acc (24550%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 7
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T24550 Logic.eq_refl Logic.eq_refl Logic.eq_refl S24550 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_23907.
 rewrite V24550.
 reflexivity.
Qed.
Definition value_14683 (store:Store.t) : bits := if is_zero(Store.acc (23905%num) store) then value_23907 store else low 7 ([:: false; false; false; false; false; false; true]).
Lemma field_14683 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (14683%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (14683%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (14683%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_14683(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T23907 [S23907 V23907]]:=field_23907 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14683%num) ((@Emux VarOrder.T (@Eref VarOrder.T (23905%num)) (@Econst VarOrder.T (Fuint 7) [:: false; false; false; false; false; false; true]) (@Eref VarOrder.T (23907%num)))) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 11 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (14683%num) (23905%num) ((@Econst VarOrder.T (Fuint 7) [:: false; false; false; false; false; false; true])) ((@Eref VarOrder.T (23907%num))) 7 7 7 ([:: false; false; false; false; false; false; true]) (Store.acc (23907%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 7
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T23907 Logic.eq_refl Logic.eq_refl Logic.eq_refl S23907 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_14683.
 rewrite V23907.
 reflexivity.
Qed.
Definition value_14543 (store:Store.t) : bits := if is_zero(Store.acc (9772%num) store) then value_14682 store else value_14683 store.
Lemma field_14543 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (14543%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (14543%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (14543%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_14543(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T14683 [S14683 V14683]]:=field_14683 view.
 have [T14682 [S14682 V14682]]:=field_14682 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14543%num) ((@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14683%num)) (@Eref VarOrder.T (14682%num)))) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 12 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (14543%num) (9772%num) ((@Eref VarOrder.T (14683%num))) ((@Eref VarOrder.T (14682%num))) 7 7 7 (Store.acc (14683%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc (14682%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 7
 Logic.eq_refl Logic.eq_refl T14683 T14682 Logic.eq_refl Logic.eq_refl S14683 S14682 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_14543.
 rewrite V14683 V14682.
 reflexivity.
Qed.
Definition value_10270 (store:Store.t) : bits := value_14543 store.
Lemma field_10270 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (10270%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (10270%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (10270%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_10270(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T14543 [S14543 V14543]]:=field_14543 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (10270%num) ((@Eref VarOrder.T (14543%num))) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 13 Logic.eq_refl).
 have [Typ Value]:=ScalarNodeProjection.ScalarNodeProjection.reference_node choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (10270%num) (14543%num) 7 T14543 S14543 Node.
 split; first exact Typ. split; [rewrite Value; exact S14543|].
 rewrite Value V14543. reflexivity.
Qed.
Definition value_10052 (store:Store.t) : bits := value_10270 store.
Lemma field_10052 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (10052%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (10052%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (10052%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_10052(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T10270 [S10270 V10270]]:=field_10270 view.
 have Typ:TE.vtyp (10052%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7.
 { apply ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.wire_type.
 cbn [ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.wires List.In];tauto. }
 have Value:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (10052%num) (10270%num) 7 (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 14 Logic.eq_refl) Typ.
 rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ S10270) in Value.
 split; first exact Typ. split; [rewrite Value; exact S10270|].
 rewrite Value V10270. reflexivity.
Qed.
Definition value_9119 (store:Store.t) : bits := value_10052 store.
Lemma field_9119 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (9119%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (9119%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (9119%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_9119(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T10052 [S10052 V10052]]:=field_10052 view.
 have Typ:TE.vtyp (9119%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7.
 { apply ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.wire_type.
 cbn [ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.wires List.In];tauto. }
 have Value:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (9119%num) (10052%num) 7 (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 15 Logic.eq_refl) Typ.
 rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ S10052) in Value.
 split; first exact Typ. split; [rewrite Value; exact S10052|].
 rewrite Value V10052. reflexivity.
Qed.
Lemma value_14682_range store : value_14682 store \in legal_widths.
Proof.
 unfold value_14682.
 vm_compute. reflexivity.
Qed.
Lemma value_30548_range store : value_30548 store \in legal_widths.
Proof.
 unfold value_30548.
 destruct(is_zero(Store.acc (30795%num) store)).
 - exact(value_14682_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_30549_range store : value_30549 store \in legal_widths.
Proof.
 unfold value_30549.
 destruct(is_zero(Store.acc (30587%num) store)).
 - exact(value_30548_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_30299_range store : value_30299 store \in legal_widths.
Proof.
 unfold value_30299.
 destruct(is_zero(Store.acc (30547%num) store)).
 - exact(value_30548_range store).
 - exact(value_30549_range store).
Qed.
Lemma value_30300_range store : value_30300 store \in legal_widths.
Proof.
 unfold value_30300.
 destruct(is_zero(Store.acc (30338%num) store)).
 - exact(value_30299_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_28099_range store : value_28099 store \in legal_widths.
Proof.
 unfold value_28099.
 destruct(is_zero(Store.acc (30298%num) store)).
 - exact(value_30299_range store).
 - exact(value_30300_range store).
Qed.
Lemma value_28100_range store : value_28100 store \in legal_widths.
Proof.
 unfold value_28100.
 destruct(is_zero(Store.acc (28138%num) store)).
 - exact(value_28099_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_27563_range store : value_27563 store \in legal_widths.
Proof.
 unfold value_27563.
 destruct(is_zero(Store.acc (28098%num) store)).
 - exact(value_28099_range store).
 - exact(value_28100_range store).
Qed.
Lemma value_26846_range store : value_26846 store \in legal_widths.
Proof.
 unfold value_26846.
 destruct(is_zero(Store.acc (27562%num) store)).
 - exact(value_27563_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_24550_range store : value_24550 store \in legal_widths.
Proof.
 unfold value_24550.
 destruct(is_zero(Store.acc (26844%num) store)).
 - exact(value_26846_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_23907_range store : value_23907 store \in legal_widths.
Proof.
 unfold value_23907.
 destruct(is_zero(Store.acc (24549%num) store)).
 - exact(value_24550_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_14683_range store : value_14683 store \in legal_widths.
Proof.
 unfold value_14683.
 destruct(is_zero(Store.acc (23905%num) store)).
 - exact(value_23907_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_14543_range store : value_14543 store \in legal_widths.
Proof.
 unfold value_14543.
 destruct(is_zero(Store.acc (9772%num) store)).
 - exact(value_14682_range store).
 - exact(value_14683_range store).
Qed.
Lemma value_10270_range store : value_10270 store \in legal_widths.
Proof.
 unfold value_10270.
 exact(value_14543_range store).
Qed.
Lemma value_10052_range store : value_10052 store \in legal_widths.
Proof.
 unfold value_10052.
 exact(value_10270_range store).
Qed.
Lemma value_9119_range store : value_9119 store \in legal_widths.
Proof.
 unfold value_9119.
 exact(value_10052_range store).
Qed.
Theorem actual_width_range {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (9119%num)(ActualRegisterLane.ActualRegisterLane.lane_store view) \in legal_widths.
Proof.
 have [_ [Size Norm]]:=field_9119 view.
 have Low:=@low_size (Store.acc (9119%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 rewrite Size in Low. rewrite -Low Norm. exact(value_9119_range _).
Qed.
Print Assumptions field_9119.
Print Assumptions actual_width_range.
End ReferenceStoreWidthView.
