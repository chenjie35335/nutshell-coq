From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ReferenceMemoryWidthBindings ScalarNodeProjection DecoderPriorityProjection ActualRegisterLane.
Module ReferenceLoadWidthView.
Definition legal_widths : seq bits := [::from_nat 7 0;from_nat 7 8;from_nat 7 16;from_nat 7 32;from_nat 7 64].
Definition value_14686 (store:Store.t) : bits := low 7 ([:: false; false; false; false; false; false; false]).
Lemma field_14686 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (14686%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (14686%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (14686%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_14686(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14686%num) ((@Econst VarOrder.T (Fuint 7) [:: false; false; false; false; false; false; false])) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 16 Logic.eq_refl).
 have [Typ Value]:=ScalarNodeProjection.ScalarNodeProjection.constant_node choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (14686%num) 7 ([:: false; false; false; false; false; false; false]) Logic.eq_refl Node.
 split; first exact Typ. split; [rewrite Value; reflexivity|].
 rewrite Value. reflexivity.
Qed.
Definition value_32463 (store:Store.t) : bits := if is_zero(Store.acc (32486%num) store) then value_14686 store else low 7 ([:: false; false; false; true]).
Lemma field_32463 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (32463%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (32463%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (32463%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_32463(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T14686 [S14686 V14686]]:=field_14686 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (32463%num) ((@Emux VarOrder.T (@Eref VarOrder.T (32486%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]) (@Eref VarOrder.T (14686%num)))) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 17 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (32463%num) (32486%num) ((@Econst VarOrder.T (Fuint 4) [:: false; false; false; true])) ((@Eref VarOrder.T (14686%num))) 4 7 7 ([:: false; false; false; true]) (Store.acc (14686%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 7
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T14686 Logic.eq_refl Logic.eq_refl Logic.eq_refl S14686 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_32463.
 rewrite V14686.
 reflexivity.
Qed.
Definition value_32104 (store:Store.t) : bits := if is_zero(Store.acc (32400%num) store) then value_14686 store else value_32463 store.
Lemma field_32104 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (32104%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (32104%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (32104%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_32104(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T32463 [S32463 V32463]]:=field_32463 view.
 have [T14686 [S14686 V14686]]:=field_14686 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (32104%num) ((@Emux VarOrder.T (@Eref VarOrder.T (32400%num)) (@Eref VarOrder.T (32463%num)) (@Eref VarOrder.T (14686%num)))) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 18 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (32104%num) (32400%num) ((@Eref VarOrder.T (32463%num))) ((@Eref VarOrder.T (14686%num))) 7 7 7 (Store.acc (32463%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc (14686%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 7
 Logic.eq_refl Logic.eq_refl T32463 T14686 Logic.eq_refl Logic.eq_refl S32463 S14686 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_32104.
 rewrite V32463 V14686.
 reflexivity.
Qed.
Definition value_32105 (store:Store.t) : bits := if is_zero(Store.acc (32143%num) store) then value_32104 store else low 7 ([:: false; false; false; false; true]).
Lemma field_32105 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (32105%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (32105%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (32105%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_32105(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T32104 [S32104 V32104]]:=field_32104 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (32105%num) ((@Emux VarOrder.T (@Eref VarOrder.T (32143%num)) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true]) (@Eref VarOrder.T (32104%num)))) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 19 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (32105%num) (32143%num) ((@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true])) ((@Eref VarOrder.T (32104%num))) 5 7 7 ([:: false; false; false; false; true]) (Store.acc (32104%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 7
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T32104 Logic.eq_refl Logic.eq_refl Logic.eq_refl S32104 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_32105.
 rewrite V32104.
 reflexivity.
Qed.
Definition value_31745 (store:Store.t) : bits := if is_zero(Store.acc (32041%num) store) then value_32104 store else value_32105 store.
Lemma field_31745 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (31745%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (31745%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (31745%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_31745(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T32105 [S32105 V32105]]:=field_32105 view.
 have [T32104 [S32104 V32104]]:=field_32104 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (31745%num) ((@Emux VarOrder.T (@Eref VarOrder.T (32041%num)) (@Eref VarOrder.T (32105%num)) (@Eref VarOrder.T (32104%num)))) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 20 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (31745%num) (32041%num) ((@Eref VarOrder.T (32105%num))) ((@Eref VarOrder.T (32104%num))) 7 7 7 (Store.acc (32105%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc (32104%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 7
 Logic.eq_refl Logic.eq_refl T32105 T32104 Logic.eq_refl Logic.eq_refl S32105 S32104 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_31745.
 rewrite V32105 V32104.
 reflexivity.
Qed.
Definition value_31746 (store:Store.t) : bits := if is_zero(Store.acc (31784%num) store) then value_31745 store else low 7 ([:: false; false; false; false; false; true]).
Lemma field_31746 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (31746%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (31746%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (31746%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_31746(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T31745 [S31745 V31745]]:=field_31745 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (31746%num) ((@Emux VarOrder.T (@Eref VarOrder.T (31784%num)) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true]) (@Eref VarOrder.T (31745%num)))) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 21 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (31746%num) (31784%num) ((@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true])) ((@Eref VarOrder.T (31745%num))) 6 7 7 ([:: false; false; false; false; false; true]) (Store.acc (31745%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 7
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T31745 Logic.eq_refl Logic.eq_refl Logic.eq_refl S31745 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_31746.
 rewrite V31745.
 reflexivity.
Qed.
Definition value_31440 (store:Store.t) : bits := if is_zero(Store.acc (31682%num) store) then value_31745 store else value_31746 store.
Lemma field_31440 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (31440%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (31440%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (31440%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_31440(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T31746 [S31746 V31746]]:=field_31746 view.
 have [T31745 [S31745 V31745]]:=field_31745 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (31440%num) ((@Emux VarOrder.T (@Eref VarOrder.T (31682%num)) (@Eref VarOrder.T (31746%num)) (@Eref VarOrder.T (31745%num)))) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 22 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (31440%num) (31682%num) ((@Eref VarOrder.T (31746%num))) ((@Eref VarOrder.T (31745%num))) 7 7 7 (Store.acc (31746%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc (31745%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 7
 Logic.eq_refl Logic.eq_refl T31746 T31745 Logic.eq_refl Logic.eq_refl S31746 S31745 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_31440.
 rewrite V31746 V31745.
 reflexivity.
Qed.
Definition value_31084 (store:Store.t) : bits := if is_zero(Store.acc (31377%num) store) then value_31440 store else low 7 ([:: false; false; false; true]).
Lemma field_31084 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (31084%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (31084%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (31084%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_31084(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T31440 [S31440 V31440]]:=field_31440 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (31084%num) ((@Emux VarOrder.T (@Eref VarOrder.T (31377%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]) (@Eref VarOrder.T (31440%num)))) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 23 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (31084%num) (31377%num) ((@Econst VarOrder.T (Fuint 4) [:: false; false; false; true])) ((@Eref VarOrder.T (31440%num))) 4 7 7 ([:: false; false; false; true]) (Store.acc (31440%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 7
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T31440 Logic.eq_refl Logic.eq_refl Logic.eq_refl S31440 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_31084.
 rewrite V31440.
 reflexivity.
Qed.
Definition value_31085 (store:Store.t) : bits := if is_zero(Store.acc (31123%num) store) then value_31084 store else low 7 ([:: false; false; false; false; true]).
Lemma field_31085 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (31085%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (31085%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (31085%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_31085(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T31084 [S31084 V31084]]:=field_31084 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (31085%num) ((@Emux VarOrder.T (@Eref VarOrder.T (31123%num)) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true]) (@Eref VarOrder.T (31084%num)))) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 24 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (31085%num) (31123%num) ((@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true])) ((@Eref VarOrder.T (31084%num))) 5 7 7 ([:: false; false; false; false; true]) (Store.acc (31084%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 7
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T31084 Logic.eq_refl Logic.eq_refl Logic.eq_refl S31084 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_31085.
 rewrite V31084.
 reflexivity.
Qed.
Definition value_28767 (store:Store.t) : bits := if is_zero(Store.acc (31021%num) store) then value_31084 store else value_31085 store.
Lemma field_28767 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (28767%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (28767%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (28767%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_28767(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T31085 [S31085 V31085]]:=field_31085 view.
 have [T31084 [S31084 V31084]]:=field_31084 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (28767%num) ((@Emux VarOrder.T (@Eref VarOrder.T (31021%num)) (@Eref VarOrder.T (31085%num)) (@Eref VarOrder.T (31084%num)))) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 25 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (28767%num) (31021%num) ((@Eref VarOrder.T (31085%num))) ((@Eref VarOrder.T (31084%num))) 7 7 7 (Store.acc (31085%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc (31084%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 7
 Logic.eq_refl Logic.eq_refl T31085 T31084 Logic.eq_refl Logic.eq_refl S31085 S31084 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_28767.
 rewrite V31085 V31084.
 reflexivity.
Qed.
Definition value_28768 (store:Store.t) : bits := if is_zero(Store.acc (28806%num) store) then value_28767 store else low 7 ([:: false; false; false; false; false; true]).
Lemma field_28768 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (28768%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (28768%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (28768%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_28768(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T28767 [S28767 V28767]]:=field_28767 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (28768%num) ((@Emux VarOrder.T (@Eref VarOrder.T (28806%num)) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true]) (@Eref VarOrder.T (28767%num)))) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 26 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (28768%num) (28806%num) ((@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true])) ((@Eref VarOrder.T (28767%num))) 6 7 7 ([:: false; false; false; false; false; true]) (Store.acc (28767%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 7
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T28767 Logic.eq_refl Logic.eq_refl Logic.eq_refl S28767 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_28768.
 rewrite V28767.
 reflexivity.
Qed.
Definition value_28410 (store:Store.t) : bits := if is_zero(Store.acc (28704%num) store) then value_28767 store else value_28768 store.
Lemma field_28410 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (28410%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (28410%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (28410%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_28410(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T28768 [S28768 V28768]]:=field_28768 view.
 have [T28767 [S28767 V28767]]:=field_28767 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (28410%num) ((@Emux VarOrder.T (@Eref VarOrder.T (28704%num)) (@Eref VarOrder.T (28768%num)) (@Eref VarOrder.T (28767%num)))) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 27 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (28410%num) (28704%num) ((@Eref VarOrder.T (28768%num))) ((@Eref VarOrder.T (28767%num))) 7 7 7 (Store.acc (28768%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc (28767%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 7
 Logic.eq_refl Logic.eq_refl T28768 T28767 Logic.eq_refl Logic.eq_refl S28768 S28767 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_28410.
 rewrite V28768 V28767.
 reflexivity.
Qed.
Definition value_28411 (store:Store.t) : bits := if is_zero(Store.acc (28449%num) store) then value_28410 store else low 7 ([:: false; false; false; false; false; false; true]).
Lemma field_28411 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (28411%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (28411%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (28411%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_28411(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T28410 [S28410 V28410]]:=field_28410 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (28411%num) ((@Emux VarOrder.T (@Eref VarOrder.T (28449%num)) (@Econst VarOrder.T (Fuint 7) [:: false; false; false; false; false; false; true]) (@Eref VarOrder.T (28410%num)))) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 28 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (28411%num) (28449%num) ((@Econst VarOrder.T (Fuint 7) [:: false; false; false; false; false; false; true])) ((@Eref VarOrder.T (28410%num))) 7 7 7 ([:: false; false; false; false; false; false; true]) (Store.acc (28410%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 7
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T28410 Logic.eq_refl Logic.eq_refl Logic.eq_refl S28410 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_28411.
 rewrite V28410.
 reflexivity.
Qed.
Definition value_27853 (store:Store.t) : bits := if is_zero(Store.acc (28347%num) store) then value_28410 store else value_28411 store.
Lemma field_27853 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (27853%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (27853%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (27853%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_27853(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T28411 [S28411 V28411]]:=field_28411 view.
 have [T28410 [S28410 V28410]]:=field_28410 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (27853%num) ((@Emux VarOrder.T (@Eref VarOrder.T (28347%num)) (@Eref VarOrder.T (28411%num)) (@Eref VarOrder.T (28410%num)))) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 29 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (27853%num) (28347%num) ((@Eref VarOrder.T (28411%num))) ((@Eref VarOrder.T (28410%num))) 7 7 7 (Store.acc (28411%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc (28410%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 7
 Logic.eq_refl Logic.eq_refl T28411 T28410 Logic.eq_refl Logic.eq_refl S28411 S28410 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_27853.
 rewrite V28411 V28410.
 reflexivity.
Qed.
Definition value_27230 (store:Store.t) : bits := if is_zero(Store.acc (27790%num) store) then value_27853 store else low 7 ([:: false; false; false; false; false; true]).
Lemma field_27230 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (27230%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (27230%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (27230%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_27230(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T27853 [S27853 V27853]]:=field_27853 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (27230%num) ((@Emux VarOrder.T (@Eref VarOrder.T (27790%num)) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true]) (@Eref VarOrder.T (27853%num)))) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 30 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (27230%num) (27790%num) ((@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true])) ((@Eref VarOrder.T (27853%num))) 6 7 7 ([:: false; false; false; false; false; true]) (Store.acc (27853%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 7
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T27853 Logic.eq_refl Logic.eq_refl Logic.eq_refl S27853 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_27230.
 rewrite V27853.
 reflexivity.
Qed.
Definition value_24841 (store:Store.t) : bits := if is_zero(Store.acc (27167%num) store) then value_27230 store else low 7 ([:: false; false; false; false; false; true]).
Lemma field_24841 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (24841%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (24841%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (24841%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_24841(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T27230 [S27230 V27230]]:=field_27230 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (24841%num) ((@Emux VarOrder.T (@Eref VarOrder.T (27167%num)) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true]) (@Eref VarOrder.T (27230%num)))) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 31 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (24841%num) (27167%num) ((@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true])) ((@Eref VarOrder.T (27230%num))) 6 7 7 ([:: false; false; false; false; false; true]) (Store.acc (27230%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 7
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T27230 Logic.eq_refl Logic.eq_refl Logic.eq_refl S27230 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_24841.
 rewrite V27230.
 reflexivity.
Qed.
Definition value_24267 (store:Store.t) : bits := if is_zero(Store.acc (24778%num) store) then value_24841 store else low 7 ([:: false; false; false; false; false; false; true]).
Lemma field_24267 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (24267%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (24267%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (24267%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_24267(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T24841 [S24841 V24841]]:=field_24841 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (24267%num) ((@Emux VarOrder.T (@Eref VarOrder.T (24778%num)) (@Econst VarOrder.T (Fuint 7) [:: false; false; false; false; false; false; true]) (@Eref VarOrder.T (24841%num)))) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 32 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (24267%num) (24778%num) ((@Econst VarOrder.T (Fuint 7) [:: false; false; false; false; false; false; true])) ((@Eref VarOrder.T (24841%num))) 7 7 7 ([:: false; false; false; false; false; false; true]) (Store.acc (24841%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 7
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T24841 Logic.eq_refl Logic.eq_refl Logic.eq_refl S24841 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_24267.
 rewrite V24841.
 reflexivity.
Qed.
Definition value_14687 (store:Store.t) : bits := if is_zero(Store.acc (24204%num) store) then value_24267 store else low 7 ([:: false; false; false; false; false; false; true]).
Lemma field_14687 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (14687%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (14687%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (14687%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_14687(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T24267 [S24267 V24267]]:=field_24267 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14687%num) ((@Emux VarOrder.T (@Eref VarOrder.T (24204%num)) (@Econst VarOrder.T (Fuint 7) [:: false; false; false; false; false; false; true]) (@Eref VarOrder.T (24267%num)))) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 33 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (14687%num) (24204%num) ((@Econst VarOrder.T (Fuint 7) [:: false; false; false; false; false; false; true])) ((@Eref VarOrder.T (24267%num))) 7 7 7 ([:: false; false; false; false; false; false; true]) (Store.acc (24267%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 7
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T24267 Logic.eq_refl Logic.eq_refl Logic.eq_refl S24267 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_14687.
 rewrite V24267.
 reflexivity.
Qed.
Definition value_14545 (store:Store.t) : bits := if is_zero(Store.acc (9772%num) store) then value_14686 store else value_14687 store.
Lemma field_14545 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (14545%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (14545%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (14545%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_14545(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T14687 [S14687 V14687]]:=field_14687 view.
 have [T14686 [S14686 V14686]]:=field_14686 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14545%num) ((@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14687%num)) (@Eref VarOrder.T (14686%num)))) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 34 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (14545%num) (9772%num) ((@Eref VarOrder.T (14687%num))) ((@Eref VarOrder.T (14686%num))) 7 7 7 (Store.acc (14687%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc (14686%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) 7
 Logic.eq_refl Logic.eq_refl T14687 T14686 Logic.eq_refl Logic.eq_refl S14687 S14686 Logic.eq_refl Node.
 split; first exact Typ. split; first exact Size. rewrite Norm. unfold value_14545.
 rewrite V14687 V14686.
 reflexivity.
Qed.
Definition value_10273 (store:Store.t) : bits := value_14545 store.
Lemma field_10273 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (10273%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (10273%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (10273%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_10273(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T14545 [S14545 V14545]]:=field_14545 view.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (10273%num) ((@Eref VarOrder.T (14545%num))) (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 35 Logic.eq_refl).
 have [Typ Value]:=ScalarNodeProjection.ScalarNodeProjection.reference_node choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (10273%num) (14545%num) 7 T14545 S14545 Node.
 split; first exact Typ. split; [rewrite Value; exact S14545|].
 rewrite Value V14545. reflexivity.
Qed.
Definition value_10055 (store:Store.t) : bits := value_10273 store.
Lemma field_10055 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (10055%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (10055%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (10055%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_10055(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T10273 [S10273 V10273]]:=field_10273 view.
 have Typ:TE.vtyp (10055%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7.
 { apply ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.wire_type.
 cbn [ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.wires List.In];tauto. }
 have Value:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (10055%num) (10273%num) 7 (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 36 Logic.eq_refl) Typ.
 rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ S10273) in Value.
 split; first exact Typ. split; [rewrite Value; exact S10273|].
 rewrite Value V10273. reflexivity.
Qed.
Definition value_9135 (store:Store.t) : bits := value_10055 store.
Lemma field_9135 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (9135%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\
 size(Store.acc (9135%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 7 /\
 low 7(Store.acc (9135%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=value_9135(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T10055 [S10055 V10055]]:=field_10055 view.
 have Typ:TE.vtyp (9135%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7.
 { apply ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.wire_type.
 cbn [ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.wires List.In];tauto. }
 have Value:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (9135%num) (10055%num) 7 (ReferenceMemoryWidthBindings.ReferenceMemoryWidthBindings.statement_by_index 37 Logic.eq_refl) Typ.
 rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ S10055) in Value.
 split; first exact Typ. split; [rewrite Value; exact S10055|].
 rewrite Value V10055. reflexivity.
Qed.
Lemma value_14686_range store : value_14686 store \in legal_widths.
Proof.
 unfold value_14686.
 vm_compute. reflexivity.
Qed.
Lemma value_32463_range store : value_32463 store \in legal_widths.
Proof.
 unfold value_32463.
 destruct(is_zero(Store.acc (32486%num) store)).
 - exact(value_14686_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_32104_range store : value_32104 store \in legal_widths.
Proof.
 unfold value_32104.
 destruct(is_zero(Store.acc (32400%num) store)).
 - exact(value_14686_range store).
 - exact(value_32463_range store).
Qed.
Lemma value_32105_range store : value_32105 store \in legal_widths.
Proof.
 unfold value_32105.
 destruct(is_zero(Store.acc (32143%num) store)).
 - exact(value_32104_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_31745_range store : value_31745 store \in legal_widths.
Proof.
 unfold value_31745.
 destruct(is_zero(Store.acc (32041%num) store)).
 - exact(value_32104_range store).
 - exact(value_32105_range store).
Qed.
Lemma value_31746_range store : value_31746 store \in legal_widths.
Proof.
 unfold value_31746.
 destruct(is_zero(Store.acc (31784%num) store)).
 - exact(value_31745_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_31440_range store : value_31440 store \in legal_widths.
Proof.
 unfold value_31440.
 destruct(is_zero(Store.acc (31682%num) store)).
 - exact(value_31745_range store).
 - exact(value_31746_range store).
Qed.
Lemma value_31084_range store : value_31084 store \in legal_widths.
Proof.
 unfold value_31084.
 destruct(is_zero(Store.acc (31377%num) store)).
 - exact(value_31440_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_31085_range store : value_31085 store \in legal_widths.
Proof.
 unfold value_31085.
 destruct(is_zero(Store.acc (31123%num) store)).
 - exact(value_31084_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_28767_range store : value_28767 store \in legal_widths.
Proof.
 unfold value_28767.
 destruct(is_zero(Store.acc (31021%num) store)).
 - exact(value_31084_range store).
 - exact(value_31085_range store).
Qed.
Lemma value_28768_range store : value_28768 store \in legal_widths.
Proof.
 unfold value_28768.
 destruct(is_zero(Store.acc (28806%num) store)).
 - exact(value_28767_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_28410_range store : value_28410 store \in legal_widths.
Proof.
 unfold value_28410.
 destruct(is_zero(Store.acc (28704%num) store)).
 - exact(value_28767_range store).
 - exact(value_28768_range store).
Qed.
Lemma value_28411_range store : value_28411 store \in legal_widths.
Proof.
 unfold value_28411.
 destruct(is_zero(Store.acc (28449%num) store)).
 - exact(value_28410_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_27853_range store : value_27853 store \in legal_widths.
Proof.
 unfold value_27853.
 destruct(is_zero(Store.acc (28347%num) store)).
 - exact(value_28410_range store).
 - exact(value_28411_range store).
Qed.
Lemma value_27230_range store : value_27230 store \in legal_widths.
Proof.
 unfold value_27230.
 destruct(is_zero(Store.acc (27790%num) store)).
 - exact(value_27853_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_24841_range store : value_24841 store \in legal_widths.
Proof.
 unfold value_24841.
 destruct(is_zero(Store.acc (27167%num) store)).
 - exact(value_27230_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_24267_range store : value_24267 store \in legal_widths.
Proof.
 unfold value_24267.
 destruct(is_zero(Store.acc (24778%num) store)).
 - exact(value_24841_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_14687_range store : value_14687 store \in legal_widths.
Proof.
 unfold value_14687.
 destruct(is_zero(Store.acc (24204%num) store)).
 - exact(value_24267_range store).
 - vm_compute. reflexivity.
Qed.
Lemma value_14545_range store : value_14545 store \in legal_widths.
Proof.
 unfold value_14545.
 destruct(is_zero(Store.acc (9772%num) store)).
 - exact(value_14686_range store).
 - exact(value_14687_range store).
Qed.
Lemma value_10273_range store : value_10273 store \in legal_widths.
Proof.
 unfold value_10273.
 exact(value_14545_range store).
Qed.
Lemma value_10055_range store : value_10055 store \in legal_widths.
Proof.
 unfold value_10055.
 exact(value_10273_range store).
Qed.
Lemma value_9135_range store : value_9135 store \in legal_widths.
Proof.
 unfold value_9135.
 exact(value_10055_range store).
Qed.
Theorem actual_width_range {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (9135%num)(ActualRegisterLane.ActualRegisterLane.lane_store view) \in legal_widths.
Proof.
 have [_ [Size Norm]]:=field_9135 view.
 have Low:=@low_size (Store.acc (9135%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 rewrite Size in Low. rewrite -Low Norm. exact(value_9135_range _).
Qed.
Print Assumptions field_9135.
Print Assumptions actual_width_range.
End ReferenceLoadWidthView.
