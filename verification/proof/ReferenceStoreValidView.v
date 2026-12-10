From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ReferenceMemoryValidBindings ScalarNodeProjection DecoderPriorityProjection ActualRegisterLane.
Module ReferenceStoreValidView.
Definition legal_values : seq bits := [::from_nat 1 0;from_nat 1 1].
Definition value_14684 (store:Store.t) : bits := low 1 ([:: false]).
Lemma field_14684 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (14684%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (14684%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (14684%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_14684(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14684%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 0 Logic.eq_refl).
 have [Typ Value]:=ScalarNodeProjection.ScalarNodeProjection.constant_node choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (14684%num) 1 ([:: false]) Logic.eq_refl Node.
 split; first exact Typ. split; [rewrite Value; reflexivity|].
 rewrite Value. reflexivity.
Qed.
Definition value_30580 (store:Store.t) : bits := if is_zero(Store.acc (30795%num) store) then value_14684 store else low 1 ([:: true]).
Lemma field_30580 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (30580%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (30580%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (30580%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_30580(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T14684 [S14684 V14684]]:=field_14684 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (30580%num) ((@Emux VarOrder.T (@Eref VarOrder.T (30795%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (14684%num)))) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 1 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (30580%num) (30795%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (14684%num))) 1 1 1 ([:: true]) (Store.acc (14684%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 1
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T14684 Logic.eq_refl Logic.eq_refl Logic.eq_refl S14684 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_30580.
 rewrite V14684.
 reflexivity.
Qed.
Definition value_30581 (store:Store.t) : bits := if is_zero(Store.acc (30587%num) store) then value_30580 store else low 1 ([:: true]).
Lemma field_30581 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (30581%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (30581%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (30581%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_30581(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T30580 [S30580 V30580]]:=field_30580 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (30581%num) ((@Emux VarOrder.T (@Eref VarOrder.T (30587%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (30580%num)))) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 2 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (30581%num) (30587%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (30580%num))) 1 1 1 ([:: true]) (Store.acc (30580%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 1
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T30580 Logic.eq_refl Logic.eq_refl Logic.eq_refl S30580 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_30581.
 rewrite V30580.
 reflexivity.
Qed.
Definition value_30331 (store:Store.t) : bits := if is_zero(Store.acc (30547%num) store) then value_30580 store else value_30581 store.
Lemma field_30331 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (30331%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (30331%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (30331%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_30331(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T30581 [S30581 V30581]]:=field_30581 view.
 have [T30580 [S30580 V30580]]:=field_30580 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (30331%num) ((@Emux VarOrder.T (@Eref VarOrder.T (30547%num)) (@Eref VarOrder.T (30581%num)) (@Eref VarOrder.T (30580%num)))) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 3 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (30331%num) (30547%num) ((@Eref VarOrder.T (30581%num))) ((@Eref VarOrder.T (30580%num))) 1 1 1 (Store.acc (30581%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc (30580%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 1
 Logic.eq_refl Logic.eq_refl T30581 T30580 Logic.eq_refl Logic.eq_refl S30581 S30580 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_30331.
 rewrite V30581 V30580.
 reflexivity.
Qed.
Definition value_30332 (store:Store.t) : bits := if is_zero(Store.acc (30338%num) store) then value_30331 store else low 1 ([:: true]).
Lemma field_30332 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (30332%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (30332%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (30332%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_30332(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T30331 [S30331 V30331]]:=field_30331 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (30332%num) ((@Emux VarOrder.T (@Eref VarOrder.T (30338%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (30331%num)))) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 4 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (30332%num) (30338%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (30331%num))) 1 1 1 ([:: true]) (Store.acc (30331%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 1
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T30331 Logic.eq_refl Logic.eq_refl Logic.eq_refl S30331 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_30332.
 rewrite V30331.
 reflexivity.
Qed.
Definition value_28131 (store:Store.t) : bits := if is_zero(Store.acc (30298%num) store) then value_30331 store else value_30332 store.
Lemma field_28131 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (28131%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (28131%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (28131%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_28131(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T30332 [S30332 V30332]]:=field_30332 view.
 have [T30331 [S30331 V30331]]:=field_30331 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (28131%num) ((@Emux VarOrder.T (@Eref VarOrder.T (30298%num)) (@Eref VarOrder.T (30332%num)) (@Eref VarOrder.T (30331%num)))) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 5 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (28131%num) (30298%num) ((@Eref VarOrder.T (30332%num))) ((@Eref VarOrder.T (30331%num))) 1 1 1 (Store.acc (30332%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc (30331%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 1
 Logic.eq_refl Logic.eq_refl T30332 T30331 Logic.eq_refl Logic.eq_refl S30332 S30331 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_28131.
 rewrite V30332 V30331.
 reflexivity.
Qed.
Definition value_28132 (store:Store.t) : bits := if is_zero(Store.acc (28138%num) store) then value_28131 store else low 1 ([:: true]).
Lemma field_28132 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (28132%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (28132%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (28132%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_28132(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T28131 [S28131 V28131]]:=field_28131 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (28132%num) ((@Emux VarOrder.T (@Eref VarOrder.T (28138%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (28131%num)))) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 6 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (28132%num) (28138%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (28131%num))) 1 1 1 ([:: true]) (Store.acc (28131%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 1
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T28131 Logic.eq_refl Logic.eq_refl Logic.eq_refl S28131 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_28132.
 rewrite V28131.
 reflexivity.
Qed.
Definition value_27594 (store:Store.t) : bits := if is_zero(Store.acc (28098%num) store) then value_28131 store else value_28132 store.
Lemma field_27594 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (27594%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (27594%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (27594%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_27594(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T28132 [S28132 V28132]]:=field_28132 view.
 have [T28131 [S28131 V28131]]:=field_28131 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (27594%num) ((@Emux VarOrder.T (@Eref VarOrder.T (28098%num)) (@Eref VarOrder.T (28132%num)) (@Eref VarOrder.T (28131%num)))) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 7 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (27594%num) (28098%num) ((@Eref VarOrder.T (28132%num))) ((@Eref VarOrder.T (28131%num))) 1 1 1 (Store.acc (28132%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc (28131%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 1
 Logic.eq_refl Logic.eq_refl T28132 T28131 Logic.eq_refl Logic.eq_refl S28132 S28131 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_27594.
 rewrite V28132 V28131.
 reflexivity.
Qed.
Definition value_26877 (store:Store.t) : bits := if is_zero(Store.acc (27562%num) store) then value_27594 store else low 1 ([:: true]).
Lemma field_26877 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (26877%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (26877%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (26877%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_26877(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T27594 [S27594 V27594]]:=field_27594 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (26877%num) ((@Emux VarOrder.T (@Eref VarOrder.T (27562%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (27594%num)))) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 8 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (26877%num) (27562%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (27594%num))) 1 1 1 ([:: true]) (Store.acc (27594%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 1
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T27594 Logic.eq_refl Logic.eq_refl Logic.eq_refl S27594 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_26877.
 rewrite V27594.
 reflexivity.
Qed.
Definition value_24581 (store:Store.t) : bits := if is_zero(Store.acc (26844%num) store) then value_26877 store else low 1 ([:: true]).
Lemma field_24581 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (24581%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (24581%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (24581%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_24581(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T26877 [S26877 V26877]]:=field_26877 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (24581%num) ((@Emux VarOrder.T (@Eref VarOrder.T (26844%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (26877%num)))) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 9 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (24581%num) (26844%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (26877%num))) 1 1 1 ([:: true]) (Store.acc (26877%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 1
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T26877 Logic.eq_refl Logic.eq_refl Logic.eq_refl S26877 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_24581.
 rewrite V26877.
 reflexivity.
Qed.
Definition value_23938 (store:Store.t) : bits := if is_zero(Store.acc (24549%num) store) then value_24581 store else low 1 ([:: true]).
Lemma field_23938 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (23938%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (23938%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (23938%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_23938(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T24581 [S24581 V24581]]:=field_24581 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (23938%num) ((@Emux VarOrder.T (@Eref VarOrder.T (24549%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (24581%num)))) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 10 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (23938%num) (24549%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (24581%num))) 1 1 1 ([:: true]) (Store.acc (24581%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 1
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T24581 Logic.eq_refl Logic.eq_refl Logic.eq_refl S24581 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_23938.
 rewrite V24581.
 reflexivity.
Qed.
Definition value_14685 (store:Store.t) : bits := if is_zero(Store.acc (23905%num) store) then value_23938 store else low 1 ([:: true]).
Lemma field_14685 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (14685%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (14685%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (14685%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_14685(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T23938 [S23938 V23938]]:=field_23938 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14685%num) ((@Emux VarOrder.T (@Eref VarOrder.T (23905%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (23938%num)))) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 11 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (14685%num) (23905%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (23938%num))) 1 1 1 ([:: true]) (Store.acc (23938%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 1
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T23938 Logic.eq_refl Logic.eq_refl Logic.eq_refl S23938 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_14685.
 rewrite V23938.
 reflexivity.
Qed.
Definition value_14544 (store:Store.t) : bits := if is_zero(Store.acc (9772%num) store) then value_14684 store else value_14685 store.
Lemma field_14544 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (14544%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (14544%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (14544%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_14544(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T14685 [S14685 V14685]]:=field_14685 view.
 have [T14684 [S14684 V14684]]:=field_14684 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14544%num) ((@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14685%num)) (@Eref VarOrder.T (14684%num)))) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 12 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (14544%num) (9772%num) ((@Eref VarOrder.T (14685%num))) ((@Eref VarOrder.T (14684%num))) 1 1 1 (Store.acc (14685%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc (14684%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 1
 Logic.eq_refl Logic.eq_refl T14685 T14684 Logic.eq_refl Logic.eq_refl S14685 S14684 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_14544.
 rewrite V14685 V14684.
 reflexivity.
Qed.
Definition value_10272 (store:Store.t) : bits := value_14544 store.
Lemma field_10272 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (10272%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (10272%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (10272%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_10272(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T14544 [S14544 V14544]]:=field_14544 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (10272%num) ((@Eref VarOrder.T (14544%num))) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 13 Logic.eq_refl).
 have [Typ Value]:=ScalarNodeProjection.ScalarNodeProjection.reference_node choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (10272%num) (14544%num) 1 T14544 S14544 Node.
 split; first exact Typ. split; [rewrite Value; exact S14544|].
 rewrite Value V14544. reflexivity.
Qed.
Definition value_10054 (store:Store.t) : bits := value_10272 store.
Lemma field_10054 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (10054%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (10054%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (10054%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_10054(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T10272 [S10272 V10272]]:=field_10272 view.
 have Typ:TE.vtyp (10054%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.wire_type.
 cbn [ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.wires List.In];tauto. }
 have Value:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (10054%num) (10272%num) 1 (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 14 Logic.eq_refl) Typ.
 rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ S10272) in Value.
 split; first exact Typ. split; [rewrite Value; exact S10272|].
 rewrite Value V10272. reflexivity.
Qed.
Definition value_8774 (store:Store.t) : bits := value_10054 store.
Lemma field_8774 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (8774%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (8774%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (8774%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_8774(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T10054 [S10054 V10054]]:=field_10054 view.
 have Typ:TE.vtyp (8774%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.wire_type.
 cbn [ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.wires List.In];tauto. }
 have Value:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8774%num) (10054%num) 1 (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 15 Logic.eq_refl) Typ.
 rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ S10054) in Value.
 split; first exact Typ. split; [rewrite Value; exact S10054|].
 rewrite Value V10054. reflexivity.
Qed.
Lemma value_14684_range store : value_14684 store \in legal_values.
Proof.
 unfold value_14684.
 vm_compute. reflexivity.
Qed.
Lemma value_30580_range store : value_30580 store \in legal_values.
Proof.
 unfold value_30580.
 destruct(is_zero(Store.acc (30795%num) store)).
 - exact(value_14684_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_30581_range store : value_30581 store \in legal_values.
Proof.
 unfold value_30581.
 destruct(is_zero(Store.acc (30587%num) store)).
 - exact(value_30580_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_30331_range store : value_30331 store \in legal_values.
Proof.
 unfold value_30331.
 destruct(is_zero(Store.acc (30547%num) store)).
 - exact(value_30580_range store).
 - exact(value_30581_range store).
Qed.
Lemma value_30332_range store : value_30332 store \in legal_values.
Proof.
 unfold value_30332.
 destruct(is_zero(Store.acc (30338%num) store)).
 - exact(value_30331_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_28131_range store : value_28131 store \in legal_values.
Proof.
 unfold value_28131.
 destruct(is_zero(Store.acc (30298%num) store)).
 - exact(value_30331_range store).
 - exact(value_30332_range store).
Qed.
Lemma value_28132_range store : value_28132 store \in legal_values.
Proof.
 unfold value_28132.
 destruct(is_zero(Store.acc (28138%num) store)).
 - exact(value_28131_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_27594_range store : value_27594 store \in legal_values.
Proof.
 unfold value_27594.
 destruct(is_zero(Store.acc (28098%num) store)).
 - exact(value_28131_range store).
 - exact(value_28132_range store).
Qed.
Lemma value_26877_range store : value_26877 store \in legal_values.
Proof.
 unfold value_26877.
 destruct(is_zero(Store.acc (27562%num) store)).
 - exact(value_27594_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_24581_range store : value_24581 store \in legal_values.
Proof.
 unfold value_24581.
 destruct(is_zero(Store.acc (26844%num) store)).
 - exact(value_26877_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_23938_range store : value_23938 store \in legal_values.
Proof.
 unfold value_23938.
 destruct(is_zero(Store.acc (24549%num) store)).
 - exact(value_24581_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_14685_range store : value_14685 store \in legal_values.
Proof.
 unfold value_14685.
 destruct(is_zero(Store.acc (23905%num) store)).
 - exact(value_23938_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_14544_range store : value_14544 store \in legal_values.
Proof.
 unfold value_14544.
 destruct(is_zero(Store.acc (9772%num) store)).
 - exact(value_14684_range store).
 - exact(value_14685_range store).
Qed.
Lemma value_10272_range store : value_10272 store \in legal_values.
Proof.
 unfold value_10272.
 exact(value_14544_range store).
Qed.
Lemma value_10054_range store : value_10054 store \in legal_values.
Proof.
 unfold value_10054.
 exact(value_10272_range store).
Qed.
Lemma value_8774_range store : value_8774 store \in legal_values.
Proof.
 unfold value_8774.
 exact(value_10054_range store).
Qed.
Theorem actual_valid_range {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (8774%num)(ActualRegisterLane.ActualRegisterLane.lane_store view) \in legal_values.
Proof.
 have [_ [Size Norm]]:=field_8774 view.
 have Low:=@low_size (Store.acc (8774%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 rewrite Size in Low. rewrite -Low Norm. exact(value_8774_range _).
Qed.
Print Assumptions field_8774.
Print Assumptions actual_valid_range.
End ReferenceStoreValidView.
