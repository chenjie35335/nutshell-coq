From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ReferenceMemoryValidBindings ScalarNodeProjection DecoderPriorityProjection ActualRegisterLane.
Module ReferenceLoadValidView.
Definition legal_values : seq bits := [::from_nat 1 0;from_nat 1 1].
Definition value_14714 (store:Store.t) : bits := low 1 ([:: false]).
Lemma field_14714 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (14714%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (14714%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (14714%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_14714(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14714%num) ((@Econst VarOrder.T (Fuint 1) [:: false])) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 16 Logic.eq_refl).
 have [Typ Value]:=ScalarNodeProjection.ScalarNodeProjection.constant_node choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (14714%num) 1 ([:: false]) Logic.eq_refl Node.
 split; first exact Typ. split; [rewrite Value; reflexivity|].
 rewrite Value. reflexivity.
Qed.
Definition value_32480 (store:Store.t) : bits := if is_zero(Store.acc (32486%num) store) then value_14714 store else low 1 ([:: true]).
Lemma field_32480 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (32480%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (32480%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (32480%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_32480(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T14714 [S14714 V14714]]:=field_14714 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (32480%num) ((@Emux VarOrder.T (@Eref VarOrder.T (32486%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (14714%num)))) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 17 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (32480%num) (32486%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (14714%num))) 1 1 1 ([:: true]) (Store.acc (14714%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 1
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T14714 Logic.eq_refl Logic.eq_refl Logic.eq_refl S14714 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_32480.
 rewrite V14714.
 reflexivity.
Qed.
Definition value_32136 (store:Store.t) : bits := if is_zero(Store.acc (32400%num) store) then value_14714 store else value_32480 store.
Lemma field_32136 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (32136%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (32136%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (32136%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_32136(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T32480 [S32480 V32480]]:=field_32480 view.
 have [T14714 [S14714 V14714]]:=field_14714 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (32136%num) ((@Emux VarOrder.T (@Eref VarOrder.T (32400%num)) (@Eref VarOrder.T (32480%num)) (@Eref VarOrder.T (14714%num)))) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 18 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (32136%num) (32400%num) ((@Eref VarOrder.T (32480%num))) ((@Eref VarOrder.T (14714%num))) 1 1 1 (Store.acc (32480%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc (14714%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 1
 Logic.eq_refl Logic.eq_refl T32480 T14714 Logic.eq_refl Logic.eq_refl S32480 S14714 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_32136.
 rewrite V32480 V14714.
 reflexivity.
Qed.
Definition value_32137 (store:Store.t) : bits := if is_zero(Store.acc (32143%num) store) then value_32136 store else low 1 ([:: true]).
Lemma field_32137 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (32137%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (32137%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (32137%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_32137(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T32136 [S32136 V32136]]:=field_32136 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (32137%num) ((@Emux VarOrder.T (@Eref VarOrder.T (32143%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (32136%num)))) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 19 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (32137%num) (32143%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (32136%num))) 1 1 1 ([:: true]) (Store.acc (32136%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 1
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T32136 Logic.eq_refl Logic.eq_refl Logic.eq_refl S32136 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_32137.
 rewrite V32136.
 reflexivity.
Qed.
Definition value_31777 (store:Store.t) : bits := if is_zero(Store.acc (32041%num) store) then value_32136 store else value_32137 store.
Lemma field_31777 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (31777%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (31777%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (31777%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_31777(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T32137 [S32137 V32137]]:=field_32137 view.
 have [T32136 [S32136 V32136]]:=field_32136 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (31777%num) ((@Emux VarOrder.T (@Eref VarOrder.T (32041%num)) (@Eref VarOrder.T (32137%num)) (@Eref VarOrder.T (32136%num)))) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 20 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (31777%num) (32041%num) ((@Eref VarOrder.T (32137%num))) ((@Eref VarOrder.T (32136%num))) 1 1 1 (Store.acc (32137%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc (32136%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 1
 Logic.eq_refl Logic.eq_refl T32137 T32136 Logic.eq_refl Logic.eq_refl S32137 S32136 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_31777.
 rewrite V32137 V32136.
 reflexivity.
Qed.
Definition value_31778 (store:Store.t) : bits := if is_zero(Store.acc (31784%num) store) then value_31777 store else low 1 ([:: true]).
Lemma field_31778 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (31778%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (31778%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (31778%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_31778(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T31777 [S31777 V31777]]:=field_31777 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (31778%num) ((@Emux VarOrder.T (@Eref VarOrder.T (31784%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (31777%num)))) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 21 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (31778%num) (31784%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (31777%num))) 1 1 1 ([:: true]) (Store.acc (31777%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 1
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T31777 Logic.eq_refl Logic.eq_refl Logic.eq_refl S31777 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_31778.
 rewrite V31777.
 reflexivity.
Qed.
Definition value_31469 (store:Store.t) : bits := if is_zero(Store.acc (31682%num) store) then value_31777 store else value_31778 store.
Lemma field_31469 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (31469%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (31469%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (31469%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_31469(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T31778 [S31778 V31778]]:=field_31778 view.
 have [T31777 [S31777 V31777]]:=field_31777 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (31469%num) ((@Emux VarOrder.T (@Eref VarOrder.T (31682%num)) (@Eref VarOrder.T (31778%num)) (@Eref VarOrder.T (31777%num)))) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 22 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (31469%num) (31682%num) ((@Eref VarOrder.T (31778%num))) ((@Eref VarOrder.T (31777%num))) 1 1 1 (Store.acc (31778%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc (31777%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 1
 Logic.eq_refl Logic.eq_refl T31778 T31777 Logic.eq_refl Logic.eq_refl S31778 S31777 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_31469.
 rewrite V31778 V31777.
 reflexivity.
Qed.
Definition value_31116 (store:Store.t) : bits := if is_zero(Store.acc (31377%num) store) then value_31469 store else low 1 ([:: true]).
Lemma field_31116 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (31116%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (31116%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (31116%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_31116(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T31469 [S31469 V31469]]:=field_31469 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (31116%num) ((@Emux VarOrder.T (@Eref VarOrder.T (31377%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (31469%num)))) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 23 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (31116%num) (31377%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (31469%num))) 1 1 1 ([:: true]) (Store.acc (31469%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 1
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T31469 Logic.eq_refl Logic.eq_refl Logic.eq_refl S31469 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_31116.
 rewrite V31469.
 reflexivity.
Qed.
Definition value_31117 (store:Store.t) : bits := if is_zero(Store.acc (31123%num) store) then value_31116 store else low 1 ([:: true]).
Lemma field_31117 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (31117%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (31117%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (31117%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_31117(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T31116 [S31116 V31116]]:=field_31116 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (31117%num) ((@Emux VarOrder.T (@Eref VarOrder.T (31123%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (31116%num)))) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 24 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (31117%num) (31123%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (31116%num))) 1 1 1 ([:: true]) (Store.acc (31116%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 1
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T31116 Logic.eq_refl Logic.eq_refl Logic.eq_refl S31116 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_31117.
 rewrite V31116.
 reflexivity.
Qed.
Definition value_28799 (store:Store.t) : bits := if is_zero(Store.acc (31021%num) store) then value_31116 store else value_31117 store.
Lemma field_28799 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (28799%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (28799%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (28799%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_28799(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T31117 [S31117 V31117]]:=field_31117 view.
 have [T31116 [S31116 V31116]]:=field_31116 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (28799%num) ((@Emux VarOrder.T (@Eref VarOrder.T (31021%num)) (@Eref VarOrder.T (31117%num)) (@Eref VarOrder.T (31116%num)))) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 25 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (28799%num) (31021%num) ((@Eref VarOrder.T (31117%num))) ((@Eref VarOrder.T (31116%num))) 1 1 1 (Store.acc (31117%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc (31116%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 1
 Logic.eq_refl Logic.eq_refl T31117 T31116 Logic.eq_refl Logic.eq_refl S31117 S31116 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_28799.
 rewrite V31117 V31116.
 reflexivity.
Qed.
Definition value_28800 (store:Store.t) : bits := if is_zero(Store.acc (28806%num) store) then value_28799 store else low 1 ([:: true]).
Lemma field_28800 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (28800%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (28800%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (28800%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_28800(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T28799 [S28799 V28799]]:=field_28799 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (28800%num) ((@Emux VarOrder.T (@Eref VarOrder.T (28806%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (28799%num)))) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 26 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (28800%num) (28806%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (28799%num))) 1 1 1 ([:: true]) (Store.acc (28799%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 1
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T28799 Logic.eq_refl Logic.eq_refl Logic.eq_refl S28799 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_28800.
 rewrite V28799.
 reflexivity.
Qed.
Definition value_28442 (store:Store.t) : bits := if is_zero(Store.acc (28704%num) store) then value_28799 store else value_28800 store.
Lemma field_28442 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (28442%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (28442%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (28442%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_28442(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T28800 [S28800 V28800]]:=field_28800 view.
 have [T28799 [S28799 V28799]]:=field_28799 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (28442%num) ((@Emux VarOrder.T (@Eref VarOrder.T (28704%num)) (@Eref VarOrder.T (28800%num)) (@Eref VarOrder.T (28799%num)))) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 27 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (28442%num) (28704%num) ((@Eref VarOrder.T (28800%num))) ((@Eref VarOrder.T (28799%num))) 1 1 1 (Store.acc (28800%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc (28799%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 1
 Logic.eq_refl Logic.eq_refl T28800 T28799 Logic.eq_refl Logic.eq_refl S28800 S28799 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_28442.
 rewrite V28800 V28799.
 reflexivity.
Qed.
Definition value_28443 (store:Store.t) : bits := if is_zero(Store.acc (28449%num) store) then value_28442 store else low 1 ([:: true]).
Lemma field_28443 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (28443%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (28443%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (28443%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_28443(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T28442 [S28442 V28442]]:=field_28442 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (28443%num) ((@Emux VarOrder.T (@Eref VarOrder.T (28449%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (28442%num)))) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 28 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (28443%num) (28449%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (28442%num))) 1 1 1 ([:: true]) (Store.acc (28442%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 1
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T28442 Logic.eq_refl Logic.eq_refl Logic.eq_refl S28442 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_28443.
 rewrite V28442.
 reflexivity.
Qed.
Definition value_27884 (store:Store.t) : bits := if is_zero(Store.acc (28347%num) store) then value_28442 store else value_28443 store.
Lemma field_27884 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (27884%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (27884%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (27884%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_27884(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T28443 [S28443 V28443]]:=field_28443 view.
 have [T28442 [S28442 V28442]]:=field_28442 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (27884%num) ((@Emux VarOrder.T (@Eref VarOrder.T (28347%num)) (@Eref VarOrder.T (28443%num)) (@Eref VarOrder.T (28442%num)))) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 29 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (27884%num) (28347%num) ((@Eref VarOrder.T (28443%num))) ((@Eref VarOrder.T (28442%num))) 1 1 1 (Store.acc (28443%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc (28442%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 1
 Logic.eq_refl Logic.eq_refl T28443 T28442 Logic.eq_refl Logic.eq_refl S28443 S28442 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_27884.
 rewrite V28443 V28442.
 reflexivity.
Qed.
Definition value_27261 (store:Store.t) : bits := if is_zero(Store.acc (27790%num) store) then value_27884 store else low 1 ([:: true]).
Lemma field_27261 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (27261%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (27261%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (27261%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_27261(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T27884 [S27884 V27884]]:=field_27884 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (27261%num) ((@Emux VarOrder.T (@Eref VarOrder.T (27790%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (27884%num)))) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 30 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (27261%num) (27790%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (27884%num))) 1 1 1 ([:: true]) (Store.acc (27884%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 1
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T27884 Logic.eq_refl Logic.eq_refl Logic.eq_refl S27884 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_27261.
 rewrite V27884.
 reflexivity.
Qed.
Definition value_24872 (store:Store.t) : bits := if is_zero(Store.acc (27167%num) store) then value_27261 store else low 1 ([:: true]).
Lemma field_24872 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (24872%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (24872%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (24872%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_24872(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T27261 [S27261 V27261]]:=field_27261 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (24872%num) ((@Emux VarOrder.T (@Eref VarOrder.T (27167%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (27261%num)))) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 31 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (24872%num) (27167%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (27261%num))) 1 1 1 ([:: true]) (Store.acc (27261%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 1
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T27261 Logic.eq_refl Logic.eq_refl Logic.eq_refl S27261 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_24872.
 rewrite V27261.
 reflexivity.
Qed.
Definition value_24298 (store:Store.t) : bits := if is_zero(Store.acc (24778%num) store) then value_24872 store else low 1 ([:: true]).
Lemma field_24298 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (24298%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (24298%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (24298%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_24298(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T24872 [S24872 V24872]]:=field_24872 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (24298%num) ((@Emux VarOrder.T (@Eref VarOrder.T (24778%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (24872%num)))) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 32 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (24298%num) (24778%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (24872%num))) 1 1 1 ([:: true]) (Store.acc (24872%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 1
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T24872 Logic.eq_refl Logic.eq_refl Logic.eq_refl S24872 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_24298.
 rewrite V24872.
 reflexivity.
Qed.
Definition value_14715 (store:Store.t) : bits := if is_zero(Store.acc (24204%num) store) then value_24298 store else low 1 ([:: true]).
Lemma field_14715 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (14715%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (14715%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (14715%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_14715(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T24298 [S24298 V24298]]:=field_24298 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14715%num) ((@Emux VarOrder.T (@Eref VarOrder.T (24204%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (24298%num)))) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 33 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (14715%num) (24204%num) ((@Econst VarOrder.T (Fuint 1) [:: true])) ((@Eref VarOrder.T (24298%num))) 1 1 1 ([:: true]) (Store.acc (24298%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 1
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T24298 Logic.eq_refl Logic.eq_refl Logic.eq_refl S24298 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_14715.
 rewrite V24298.
 reflexivity.
Qed.
Definition value_14546 (store:Store.t) : bits := if is_zero(Store.acc (9772%num) store) then value_14714 store else value_14715 store.
Lemma field_14546 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (14546%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (14546%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (14546%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_14546(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T14715 [S14715 V14715]]:=field_14715 view.
 have [T14714 [S14714 V14714]]:=field_14714 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14546%num) ((@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14715%num)) (@Eref VarOrder.T (14714%num)))) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 34 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (14546%num) (9772%num) ((@Eref VarOrder.T (14715%num))) ((@Eref VarOrder.T (14714%num))) 1 1 1 (Store.acc (14715%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc (14714%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 1
 Logic.eq_refl Logic.eq_refl T14715 T14714 Logic.eq_refl Logic.eq_refl S14715 S14714 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_14546.
 rewrite V14715 V14714.
 reflexivity.
Qed.
Definition value_10275 (store:Store.t) : bits := value_14546 store.
Lemma field_10275 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (10275%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (10275%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (10275%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_10275(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T14546 [S14546 V14546]]:=field_14546 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (10275%num) ((@Eref VarOrder.T (14546%num))) (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 35 Logic.eq_refl).
 have [Typ Value]:=ScalarNodeProjection.ScalarNodeProjection.reference_node choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (10275%num) (14546%num) 1 T14546 S14546 Node.
 split; first exact Typ. split; [rewrite Value; exact S14546|].
 rewrite Value V14546. reflexivity.
Qed.
Definition value_10057 (store:Store.t) : bits := value_10275 store.
Lemma field_10057 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (10057%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (10057%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (10057%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_10057(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T10275 [S10275 V10275]]:=field_10275 view.
 have Typ:TE.vtyp (10057%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.wire_type.
 cbn [ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.wires List.In];tauto. }
 have Value:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (10057%num) (10275%num) 1 (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 36 Logic.eq_refl) Typ.
 rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ S10275) in Value.
 split; first exact Typ. split; [rewrite Value; exact S10275|].
 rewrite Value V10275. reflexivity.
Qed.
Definition value_8781 (store:Store.t) : bits := value_10057 store.
Lemma field_8781 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (8781%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 size(Store.acc (8781%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 low 1(Store.acc (8781%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_8781(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T10057 [S10057 V10057]]:=field_10057 view.
 have Typ:TE.vtyp (8781%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.wire_type.
 cbn [ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.wires List.In];tauto. }
 have Value:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8781%num) (10057%num) 1 (ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 37 Logic.eq_refl) Typ.
 rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ S10057) in Value.
 split; first exact Typ. split; [rewrite Value; exact S10057|].
 rewrite Value V10057. reflexivity.
Qed.
Lemma value_14714_range store : value_14714 store \in legal_values.
Proof.
 unfold value_14714.
 vm_compute. reflexivity.
Qed.
Lemma value_32480_range store : value_32480 store \in legal_values.
Proof.
 unfold value_32480.
 destruct(is_zero(Store.acc (32486%num) store)).
 - exact(value_14714_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_32136_range store : value_32136 store \in legal_values.
Proof.
 unfold value_32136.
 destruct(is_zero(Store.acc (32400%num) store)).
 - exact(value_14714_range store).
 - exact(value_32480_range store).
Qed.
Lemma value_32137_range store : value_32137 store \in legal_values.
Proof.
 unfold value_32137.
 destruct(is_zero(Store.acc (32143%num) store)).
 - exact(value_32136_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_31777_range store : value_31777 store \in legal_values.
Proof.
 unfold value_31777.
 destruct(is_zero(Store.acc (32041%num) store)).
 - exact(value_32136_range store).
 - exact(value_32137_range store).
Qed.
Lemma value_31778_range store : value_31778 store \in legal_values.
Proof.
 unfold value_31778.
 destruct(is_zero(Store.acc (31784%num) store)).
 - exact(value_31777_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_31469_range store : value_31469 store \in legal_values.
Proof.
 unfold value_31469.
 destruct(is_zero(Store.acc (31682%num) store)).
 - exact(value_31777_range store).
 - exact(value_31778_range store).
Qed.
Lemma value_31116_range store : value_31116 store \in legal_values.
Proof.
 unfold value_31116.
 destruct(is_zero(Store.acc (31377%num) store)).
 - exact(value_31469_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_31117_range store : value_31117 store \in legal_values.
Proof.
 unfold value_31117.
 destruct(is_zero(Store.acc (31123%num) store)).
 - exact(value_31116_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_28799_range store : value_28799 store \in legal_values.
Proof.
 unfold value_28799.
 destruct(is_zero(Store.acc (31021%num) store)).
 - exact(value_31116_range store).
 - exact(value_31117_range store).
Qed.
Lemma value_28800_range store : value_28800 store \in legal_values.
Proof.
 unfold value_28800.
 destruct(is_zero(Store.acc (28806%num) store)).
 - exact(value_28799_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_28442_range store : value_28442 store \in legal_values.
Proof.
 unfold value_28442.
 destruct(is_zero(Store.acc (28704%num) store)).
 - exact(value_28799_range store).
 - exact(value_28800_range store).
Qed.
Lemma value_28443_range store : value_28443 store \in legal_values.
Proof.
 unfold value_28443.
 destruct(is_zero(Store.acc (28449%num) store)).
 - exact(value_28442_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_27884_range store : value_27884 store \in legal_values.
Proof.
 unfold value_27884.
 destruct(is_zero(Store.acc (28347%num) store)).
 - exact(value_28442_range store).
 - exact(value_28443_range store).
Qed.
Lemma value_27261_range store : value_27261 store \in legal_values.
Proof.
 unfold value_27261.
 destruct(is_zero(Store.acc (27790%num) store)).
 - exact(value_27884_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_24872_range store : value_24872 store \in legal_values.
Proof.
 unfold value_24872.
 destruct(is_zero(Store.acc (27167%num) store)).
 - exact(value_27261_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_24298_range store : value_24298 store \in legal_values.
Proof.
 unfold value_24298.
 destruct(is_zero(Store.acc (24778%num) store)).
 - exact(value_24872_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_14715_range store : value_14715 store \in legal_values.
Proof.
 unfold value_14715.
 destruct(is_zero(Store.acc (24204%num) store)).
 - exact(value_24298_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_14546_range store : value_14546 store \in legal_values.
Proof.
 unfold value_14546.
 destruct(is_zero(Store.acc (9772%num) store)).
 - exact(value_14714_range store).
 - exact(value_14715_range store).
Qed.
Lemma value_10275_range store : value_10275 store \in legal_values.
Proof.
 unfold value_10275.
 exact(value_14546_range store).
Qed.
Lemma value_10057_range store : value_10057 store \in legal_values.
Proof.
 unfold value_10057.
 exact(value_10275_range store).
Qed.
Lemma value_8781_range store : value_8781 store \in legal_values.
Proof.
 unfold value_8781.
 exact(value_10057_range store).
Qed.
Theorem actual_valid_range {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (8781%num)(ActualRegisterLane.ActualRegisterLane.lane_store view) \in legal_values.
Proof.
 have [_ [Size Norm]]:=field_8781 view.
 have Low:=@low_size (Store.acc (8781%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 rewrite Size in Low. rewrite -Low Norm. exact(value_8781_range _).
Qed.
Print Assumptions field_8781.
Print Assumptions actual_valid_range.
End ReferenceLoadValidView.
