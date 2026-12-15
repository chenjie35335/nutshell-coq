From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTLSUInnerTransitionBindings DecoderPriorityProjection ActualRegisterLane.
Module DUTLSUInnerTransitionView.



Definition value_45243 (store:Store.t):bits:=Store.acc 45243%num store.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Hypothesis CurrentSize:size(Store.acc 45243%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2.
Lemma field_45243 : TE.vtyp 45243%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 45243%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 /\
 low 2(Store.acc 45243%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=value_45243(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 split.
 - apply NutProof.DUTLSUInnerTransitionBindings.DUTLSUInnerTransitionBindings.wire_type. cbn[NutProof.DUTLSUInnerTransitionBindings.DUTLSUInnerTransitionBindings.wires List.In];tauto.
 - split;first exact CurrentSize. have Low:=low_size(Store.acc 45243%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   by rewrite CurrentSize in Low.
Qed.
Definition value_45511 (store:Store.t):bits:=if is_zero(Store.acc 45515%num store) then value_45243 store else low 2([:: true; false]).
Lemma field_45511 : TE.vtyp 45511%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 45511%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 /\
 low 2(Store.acc 45511%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=value_45511(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T45243 [S45243 V45243]]:=field_45243.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45511%num ((@Emux VarOrder.T (@Eref VarOrder.T (45515%num)) (@Econst VarOrder.T (Fuint 2) [:: true; false]) (@Eref VarOrder.T (45243%num)))) (NutProof.DUTLSUInnerTransitionBindings.DUTLSUInnerTransitionBindings.statement_by_index 0 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 45511%num 45515%num ((@Econst VarOrder.T (Fuint 2) [:: true; false])) ((@Eref VarOrder.T (45243%num))) 2 2 2 ([:: true; false]) (Store.acc 45243%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) 2
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T45243 Logic.eq_refl Logic.eq_refl Logic.eq_refl S45243 Logic.eq_refl Node.
 split;first exact Typ. split;first exact Size.
 rewrite Norm. unfold value_45511.
 rewrite V45243.
 reflexivity.
Qed.
Definition value_45496 (store:Store.t):bits:=if is_zero(Store.acc 45512%num store) then value_45511 store else low 2([:: false; true]).
Lemma field_45496 : TE.vtyp 45496%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 45496%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 /\
 low 2(Store.acc 45496%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=value_45496(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T45511 [S45511 V45511]]:=field_45511.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45496%num ((@Emux VarOrder.T (@Eref VarOrder.T (45512%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (45511%num)))) (NutProof.DUTLSUInnerTransitionBindings.DUTLSUInnerTransitionBindings.statement_by_index 1 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 45496%num 45512%num ((@Econst VarOrder.T (Fuint 2) [:: false; true])) ((@Eref VarOrder.T (45511%num))) 2 2 2 ([:: false; true]) (Store.acc 45511%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) 2
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T45511 Logic.eq_refl Logic.eq_refl Logic.eq_refl S45511 Logic.eq_refl Node.
 split;first exact Typ. split;first exact Size.
 rewrite Norm. unfold value_45496.
 rewrite V45511.
 reflexivity.
Qed.
Definition value_45507 (store:Store.t):bits:=if is_zero(Store.acc 45510%num store) then value_45243 store else low 2([:: false; false]).
Lemma field_45507 : TE.vtyp 45507%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 45507%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 /\
 low 2(Store.acc 45507%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=value_45507(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T45243 [S45243 V45243]]:=field_45243.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45507%num ((@Emux VarOrder.T (@Eref VarOrder.T (45510%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]) (@Eref VarOrder.T (45243%num)))) (NutProof.DUTLSUInnerTransitionBindings.DUTLSUInnerTransitionBindings.statement_by_index 2 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 45507%num 45510%num ((@Econst VarOrder.T (Fuint 2) [:: false; false])) ((@Eref VarOrder.T (45243%num))) 2 2 2 ([:: false; false]) (Store.acc 45243%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) 2
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T45243 Logic.eq_refl Logic.eq_refl Logic.eq_refl S45243 Logic.eq_refl Node.
 split;first exact Typ. split;first exact Size.
 rewrite Norm. unfold value_45507.
 rewrite V45243.
 reflexivity.
Qed.
Definition value_45499 (store:Store.t):bits:=if is_zero(Store.acc 45508%num store) then value_45507 store else low 2([:: false; true]).
Lemma field_45499 : TE.vtyp 45499%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 45499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 /\
 low 2(Store.acc 45499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=value_45499(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T45507 [S45507 V45507]]:=field_45507.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45499%num ((@Emux VarOrder.T (@Eref VarOrder.T (45508%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (45507%num)))) (NutProof.DUTLSUInnerTransitionBindings.DUTLSUInnerTransitionBindings.statement_by_index 3 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 45499%num 45508%num ((@Econst VarOrder.T (Fuint 2) [:: false; true])) ((@Eref VarOrder.T (45507%num))) 2 2 2 ([:: false; true]) (Store.acc 45507%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) 2
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T45507 Logic.eq_refl Logic.eq_refl Logic.eq_refl S45507 Logic.eq_refl Node.
 split;first exact Typ. split;first exact Size.
 rewrite Norm. unfold value_45499.
 rewrite V45507.
 reflexivity.
Qed.
Definition value_45505 (store:Store.t):bits:=if is_zero(Store.acc 45304%num store) then low 2([:: false; false]) else low 2([:: true; true]).
Lemma field_45505 : TE.vtyp 45505%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 45505%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 /\
 low 2(Store.acc 45505%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=value_45505(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45505%num ((@Emux VarOrder.T (@Eref VarOrder.T (45304%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Econst VarOrder.T (Fuint 2) [:: false; false]))) (NutProof.DUTLSUInnerTransitionBindings.DUTLSUInnerTransitionBindings.statement_by_index 4 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 45505%num 45304%num ((@Econst VarOrder.T (Fuint 2) [:: true; true])) ((@Econst VarOrder.T (Fuint 2) [:: false; false])) 2 2 2 ([:: true; true]) ([:: false; false]) 2
 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Node.
 split;first exact Typ. split;first exact Size.
 rewrite Norm. unfold value_45505.
 reflexivity.
Qed.
Definition value_45502 (store:Store.t):bits:=if is_zero(Store.acc 45506%num store) then value_45243 store else value_45505 store.
Lemma field_45502 : TE.vtyp 45502%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 45502%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 /\
 low 2(Store.acc 45502%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=value_45502(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T45505 [S45505 V45505]]:=field_45505.
 have [T45243 [S45243 V45243]]:=field_45243.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45502%num ((@Emux VarOrder.T (@Eref VarOrder.T (45506%num)) (@Eref VarOrder.T (45505%num)) (@Eref VarOrder.T (45243%num)))) (NutProof.DUTLSUInnerTransitionBindings.DUTLSUInnerTransitionBindings.statement_by_index 5 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 45502%num 45506%num ((@Eref VarOrder.T (45505%num))) ((@Eref VarOrder.T (45243%num))) 2 2 2 (Store.acc 45505%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc 45243%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) 2
 Logic.eq_refl Logic.eq_refl T45505 T45243 Logic.eq_refl Logic.eq_refl S45505 S45243 Logic.eq_refl Node.
 split;first exact Typ. split;first exact Size.
 rewrite Norm. unfold value_45502.
 rewrite V45505 V45243.
 reflexivity.
Qed.
Definition value_45501 (store:Store.t):bits:=if is_zero(Store.acc 45504%num store) then value_45243 store else low 2([:: false; false]).
Lemma field_45501 : TE.vtyp 45501%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 45501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 /\
 low 2(Store.acc 45501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=value_45501(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T45243 [S45243 V45243]]:=field_45243.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45501%num ((@Emux VarOrder.T (@Eref VarOrder.T (45504%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]) (@Eref VarOrder.T (45243%num)))) (NutProof.DUTLSUInnerTransitionBindings.DUTLSUInnerTransitionBindings.statement_by_index 6 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 45501%num 45504%num ((@Econst VarOrder.T (Fuint 2) [:: false; false])) ((@Eref VarOrder.T (45243%num))) 2 2 2 ([:: false; false]) (Store.acc 45243%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) 2
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T45243 Logic.eq_refl Logic.eq_refl Logic.eq_refl S45243 Logic.eq_refl Node.
 split;first exact Typ. split;first exact Size.
 rewrite Norm. unfold value_45501.
 rewrite V45243.
 reflexivity.
Qed.
Definition value_45498 (store:Store.t):bits:=if is_zero(Store.acc 45503%num store) then value_45501 store else value_45502 store.
Lemma field_45498 : TE.vtyp 45498%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 45498%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 /\
 low 2(Store.acc 45498%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=value_45498(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T45502 [S45502 V45502]]:=field_45502.
 have [T45501 [S45501 V45501]]:=field_45501.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45498%num ((@Emux VarOrder.T (@Eref VarOrder.T (45503%num)) (@Eref VarOrder.T (45502%num)) (@Eref VarOrder.T (45501%num)))) (NutProof.DUTLSUInnerTransitionBindings.DUTLSUInnerTransitionBindings.statement_by_index 7 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 45498%num 45503%num ((@Eref VarOrder.T (45502%num))) ((@Eref VarOrder.T (45501%num))) 2 2 2 (Store.acc 45502%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc 45501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) 2
 Logic.eq_refl Logic.eq_refl T45502 T45501 Logic.eq_refl Logic.eq_refl S45502 S45501 Logic.eq_refl Node.
 split;first exact Typ. split;first exact Size.
 rewrite Norm. unfold value_45498.
 rewrite V45502 V45501.
 reflexivity.
Qed.
Definition value_45495 (store:Store.t):bits:=if is_zero(Store.acc 45500%num store) then value_45498 store else value_45499 store.
Lemma field_45495 : TE.vtyp 45495%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 45495%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 /\
 low 2(Store.acc 45495%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=value_45495(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T45499 [S45499 V45499]]:=field_45499.
 have [T45498 [S45498 V45498]]:=field_45498.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45495%num ((@Emux VarOrder.T (@Eref VarOrder.T (45500%num)) (@Eref VarOrder.T (45499%num)) (@Eref VarOrder.T (45498%num)))) (NutProof.DUTLSUInnerTransitionBindings.DUTLSUInnerTransitionBindings.statement_by_index 8 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 45495%num 45500%num ((@Eref VarOrder.T (45499%num))) ((@Eref VarOrder.T (45498%num))) 2 2 2 (Store.acc 45499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc 45498%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) 2
 Logic.eq_refl Logic.eq_refl T45499 T45498 Logic.eq_refl Logic.eq_refl S45499 S45498 Logic.eq_refl Node.
 split;first exact Typ. split;first exact Size.
 rewrite Norm. unfold value_45495.
 rewrite V45499 V45498.
 reflexivity.
Qed.
Definition value_45242 (store:Store.t):bits:=if is_zero(Store.acc 45497%num store) then value_45495 store else value_45496 store.
Lemma field_45242 : TE.vtyp 45242%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 45242%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 /\
 low 2(Store.acc 45242%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=value_45242(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T45496 [S45496 V45496]]:=field_45496.
 have [T45495 [S45495 V45495]]:=field_45495.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45242%num ((@Emux VarOrder.T (@Eref VarOrder.T (45497%num)) (@Eref VarOrder.T (45496%num)) (@Eref VarOrder.T (45495%num)))) (NutProof.DUTLSUInnerTransitionBindings.DUTLSUInnerTransitionBindings.statement_by_index 9 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 45242%num 45497%num ((@Eref VarOrder.T (45496%num))) ((@Eref VarOrder.T (45495%num))) 2 2 2 (Store.acc 45496%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc 45495%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) 2
 Logic.eq_refl Logic.eq_refl T45496 T45495 Logic.eq_refl Logic.eq_refl S45496 S45495 Logic.eq_refl Node.
 split;first exact Typ. split;first exact Size.
 rewrite Norm. unfold value_45242.
 rewrite V45496 V45495.
 reflexivity.
Qed.
End Actual.
Print Assumptions field_45242.
End DUTLSUInnerTransitionView.
