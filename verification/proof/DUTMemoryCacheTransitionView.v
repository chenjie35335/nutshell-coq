From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTMemoryCacheTransitionBindings DecoderPriorityProjection ActualRegisterLane.
Module DUTMemoryCacheTransitionView.



Definition value_3436 (store:Store.t):bits:=Store.acc 3436%num store.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Hypothesis CurrentSize:size(Store.acc 3436%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3.
Lemma field_3436 : TE.vtyp 3436%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 3436%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 /\
 low 3(Store.acc 3436%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=value_3436(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 split.
 - apply NutProof.DUTMemoryCacheTransitionBindings.DUTMemoryCacheTransitionBindings.wire_type. cbn[NutProof.DUTMemoryCacheTransitionBindings.DUTMemoryCacheTransitionBindings.wires List.In];tauto.
 - split;first exact CurrentSize. have Low:=low_size(Store.acc 3436%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   by rewrite CurrentSize in Low.
Qed.
Definition value_3514 (store:Store.t):bits:=if is_zero(Store.acc 3437%num store) then low 3([:: true; false; false]) else low 3([:: true; true; false]).
Lemma field_3514 : TE.vtyp 3514%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 3514%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 /\
 low 3(Store.acc 3514%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=value_3514(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3514%num ((@Emux VarOrder.T (@Eref VarOrder.T (3437%num)) (@Econst VarOrder.T (Fuint 3) [:: true; true; false]) (@Econst VarOrder.T (Fuint 3) [:: true; false; false]))) (NutProof.DUTMemoryCacheTransitionBindings.DUTMemoryCacheTransitionBindings.statement_by_index 0 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 3514%num 3437%num ((@Econst VarOrder.T (Fuint 3) [:: true; true; false])) ((@Econst VarOrder.T (Fuint 3) [:: true; false; false])) 3 3 3 ([:: true; true; false]) ([:: true; false; false]) 3
 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Node.
 split;first exact Typ. split;first exact Size.
 rewrite Norm. unfold value_3514.
 reflexivity.
Qed.
Definition value_3489 (store:Store.t):bits:=if is_zero(Store.acc 3515%num store) then value_3436 store else value_3514 store.
Lemma field_3489 : TE.vtyp 3489%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 3489%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 /\
 low 3(Store.acc 3489%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=value_3489(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T3514 [S3514 V3514]]:=field_3514.
 have [T3436 [S3436 V3436]]:=field_3436.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3489%num ((@Emux VarOrder.T (@Eref VarOrder.T (3515%num)) (@Eref VarOrder.T (3514%num)) (@Eref VarOrder.T (3436%num)))) (NutProof.DUTMemoryCacheTransitionBindings.DUTMemoryCacheTransitionBindings.statement_by_index 1 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 3489%num 3515%num ((@Eref VarOrder.T (3514%num))) ((@Eref VarOrder.T (3436%num))) 3 3 3 (Store.acc 3514%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc 3436%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) 3
 Logic.eq_refl Logic.eq_refl T3514 T3436 Logic.eq_refl Logic.eq_refl S3514 S3436 Logic.eq_refl Node.
 split;first exact Typ. split;first exact Size.
 rewrite Norm. unfold value_3489.
 rewrite V3514 V3436.
 reflexivity.
Qed.
Definition value_3493 (store:Store.t):bits:=if is_zero(Store.acc 3513%num store) then value_3436 store else low 3([:: false; true; false]).
Lemma field_3493 : TE.vtyp 3493%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 3493%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 /\
 low 3(Store.acc 3493%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=value_3493(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T3436 [S3436 V3436]]:=field_3436.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3493%num ((@Emux VarOrder.T (@Eref VarOrder.T (3513%num)) (@Econst VarOrder.T (Fuint 3) [:: false; true; false]) (@Eref VarOrder.T (3436%num)))) (NutProof.DUTMemoryCacheTransitionBindings.DUTMemoryCacheTransitionBindings.statement_by_index 2 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 3493%num 3513%num ((@Econst VarOrder.T (Fuint 3) [:: false; true; false])) ((@Eref VarOrder.T (3436%num))) 3 3 3 ([:: false; true; false]) (Store.acc 3436%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) 3
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T3436 Logic.eq_refl Logic.eq_refl Logic.eq_refl S3436 Logic.eq_refl Node.
 split;first exact Typ. split;first exact Size.
 rewrite Norm. unfold value_3493.
 rewrite V3436.
 reflexivity.
Qed.
Definition value_3496 (store:Store.t):bits:=if is_zero(Store.acc 3512%num store) then value_3436 store else low 3([:: true; false; true]).
Lemma field_3496 : TE.vtyp 3496%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 3496%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 /\
 low 3(Store.acc 3496%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=value_3496(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T3436 [S3436 V3436]]:=field_3436.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3496%num ((@Emux VarOrder.T (@Eref VarOrder.T (3512%num)) (@Econst VarOrder.T (Fuint 3) [:: true; false; true]) (@Eref VarOrder.T (3436%num)))) (NutProof.DUTMemoryCacheTransitionBindings.DUTMemoryCacheTransitionBindings.statement_by_index 3 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 3496%num 3512%num ((@Econst VarOrder.T (Fuint 3) [:: true; false; true])) ((@Eref VarOrder.T (3436%num))) 3 3 3 ([:: true; false; true]) (Store.acc 3436%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) 3
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T3436 Logic.eq_refl Logic.eq_refl Logic.eq_refl S3436 Logic.eq_refl Node.
 split;first exact Typ. split;first exact Size.
 rewrite Norm. unfold value_3496.
 rewrite V3436.
 reflexivity.
Qed.
Definition value_3499 (store:Store.t):bits:=if is_zero(Store.acc 3511%num store) then value_3436 store else low 3([:: false; false; true]).
Lemma field_3499 : TE.vtyp 3499%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 3499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 /\
 low 3(Store.acc 3499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=value_3499(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T3436 [S3436 V3436]]:=field_3436.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3499%num ((@Emux VarOrder.T (@Eref VarOrder.T (3511%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; true]) (@Eref VarOrder.T (3436%num)))) (NutProof.DUTMemoryCacheTransitionBindings.DUTMemoryCacheTransitionBindings.statement_by_index 4 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 3499%num 3511%num ((@Econst VarOrder.T (Fuint 3) [:: false; false; true])) ((@Eref VarOrder.T (3436%num))) 3 3 3 ([:: false; false; true]) (Store.acc 3436%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) 3
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T3436 Logic.eq_refl Logic.eq_refl Logic.eq_refl S3436 Logic.eq_refl Node.
 split;first exact Typ. split;first exact Size.
 rewrite Norm. unfold value_3499.
 rewrite V3436.
 reflexivity.
Qed.
Definition value_3502 (store:Store.t):bits:=if is_zero(Store.acc 3509%num store) then value_3436 store else low 3([:: true; false; true]).
Lemma field_3502 : TE.vtyp 3502%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 3502%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 /\
 low 3(Store.acc 3502%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=value_3502(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T3436 [S3436 V3436]]:=field_3436.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3502%num ((@Emux VarOrder.T (@Eref VarOrder.T (3509%num)) (@Econst VarOrder.T (Fuint 3) [:: true; false; true]) (@Eref VarOrder.T (3436%num)))) (NutProof.DUTMemoryCacheTransitionBindings.DUTMemoryCacheTransitionBindings.statement_by_index 5 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 3502%num 3509%num ((@Econst VarOrder.T (Fuint 3) [:: true; false; true])) ((@Eref VarOrder.T (3436%num))) 3 3 3 ([:: true; false; true]) (Store.acc 3436%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) 3
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T3436 Logic.eq_refl Logic.eq_refl Logic.eq_refl S3436 Logic.eq_refl Node.
 split;first exact Typ. split;first exact Size.
 rewrite Norm. unfold value_3502.
 rewrite V3436.
 reflexivity.
Qed.
Definition value_3504 (store:Store.t):bits:=if is_zero(Store.acc 3506%num store) then value_3436 store else low 3([:: false; false; false]).
Lemma field_3504 : TE.vtyp 3504%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 3504%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 /\
 low 3(Store.acc 3504%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=value_3504(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T3436 [S3436 V3436]]:=field_3436.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3504%num ((@Emux VarOrder.T (@Eref VarOrder.T (3506%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (3436%num)))) (NutProof.DUTMemoryCacheTransitionBindings.DUTMemoryCacheTransitionBindings.statement_by_index 6 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 3504%num 3506%num ((@Econst VarOrder.T (Fuint 3) [:: false; false; false])) ((@Eref VarOrder.T (3436%num))) 3 3 3 ([:: false; false; false]) (Store.acc 3436%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) 3
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T3436 Logic.eq_refl Logic.eq_refl Logic.eq_refl S3436 Logic.eq_refl Node.
 split;first exact Typ. split;first exact Size.
 rewrite Norm. unfold value_3504.
 rewrite V3436.
 reflexivity.
Qed.
Definition value_3501 (store:Store.t):bits:=if is_zero(Store.acc 3505%num store) then value_3436 store else value_3504 store.
Lemma field_3501 : TE.vtyp 3501%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 3501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 /\
 low 3(Store.acc 3501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=value_3501(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T3504 [S3504 V3504]]:=field_3504.
 have [T3436 [S3436 V3436]]:=field_3436.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3501%num ((@Emux VarOrder.T (@Eref VarOrder.T (3505%num)) (@Eref VarOrder.T (3504%num)) (@Eref VarOrder.T (3436%num)))) (NutProof.DUTMemoryCacheTransitionBindings.DUTMemoryCacheTransitionBindings.statement_by_index 7 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 3501%num 3505%num ((@Eref VarOrder.T (3504%num))) ((@Eref VarOrder.T (3436%num))) 3 3 3 (Store.acc 3504%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc 3436%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) 3
 Logic.eq_refl Logic.eq_refl T3504 T3436 Logic.eq_refl Logic.eq_refl S3504 S3436 Logic.eq_refl Node.
 split;first exact Typ. split;first exact Size.
 rewrite Norm. unfold value_3501.
 rewrite V3504 V3436.
 reflexivity.
Qed.
Definition value_3498 (store:Store.t):bits:=if is_zero(Store.acc 3503%num store) then value_3501 store else value_3502 store.
Lemma field_3498 : TE.vtyp 3498%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 3498%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 /\
 low 3(Store.acc 3498%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=value_3498(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T3502 [S3502 V3502]]:=field_3502.
 have [T3501 [S3501 V3501]]:=field_3501.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3498%num ((@Emux VarOrder.T (@Eref VarOrder.T (3503%num)) (@Eref VarOrder.T (3502%num)) (@Eref VarOrder.T (3501%num)))) (NutProof.DUTMemoryCacheTransitionBindings.DUTMemoryCacheTransitionBindings.statement_by_index 8 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 3498%num 3503%num ((@Eref VarOrder.T (3502%num))) ((@Eref VarOrder.T (3501%num))) 3 3 3 (Store.acc 3502%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc 3501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) 3
 Logic.eq_refl Logic.eq_refl T3502 T3501 Logic.eq_refl Logic.eq_refl S3502 S3501 Logic.eq_refl Node.
 split;first exact Typ. split;first exact Size.
 rewrite Norm. unfold value_3498.
 rewrite V3502 V3501.
 reflexivity.
Qed.
Definition value_3495 (store:Store.t):bits:=if is_zero(Store.acc 3500%num store) then value_3498 store else value_3499 store.
Lemma field_3495 : TE.vtyp 3495%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 3495%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 /\
 low 3(Store.acc 3495%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=value_3495(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T3499 [S3499 V3499]]:=field_3499.
 have [T3498 [S3498 V3498]]:=field_3498.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3495%num ((@Emux VarOrder.T (@Eref VarOrder.T (3500%num)) (@Eref VarOrder.T (3499%num)) (@Eref VarOrder.T (3498%num)))) (NutProof.DUTMemoryCacheTransitionBindings.DUTMemoryCacheTransitionBindings.statement_by_index 9 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 3495%num 3500%num ((@Eref VarOrder.T (3499%num))) ((@Eref VarOrder.T (3498%num))) 3 3 3 (Store.acc 3499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc 3498%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) 3
 Logic.eq_refl Logic.eq_refl T3499 T3498 Logic.eq_refl Logic.eq_refl S3499 S3498 Logic.eq_refl Node.
 split;first exact Typ. split;first exact Size.
 rewrite Norm. unfold value_3495.
 rewrite V3499 V3498.
 reflexivity.
Qed.
Definition value_3492 (store:Store.t):bits:=if is_zero(Store.acc 3497%num store) then value_3495 store else value_3496 store.
Lemma field_3492 : TE.vtyp 3492%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 3492%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 /\
 low 3(Store.acc 3492%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=value_3492(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T3496 [S3496 V3496]]:=field_3496.
 have [T3495 [S3495 V3495]]:=field_3495.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3492%num ((@Emux VarOrder.T (@Eref VarOrder.T (3497%num)) (@Eref VarOrder.T (3496%num)) (@Eref VarOrder.T (3495%num)))) (NutProof.DUTMemoryCacheTransitionBindings.DUTMemoryCacheTransitionBindings.statement_by_index 10 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 3492%num 3497%num ((@Eref VarOrder.T (3496%num))) ((@Eref VarOrder.T (3495%num))) 3 3 3 (Store.acc 3496%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc 3495%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) 3
 Logic.eq_refl Logic.eq_refl T3496 T3495 Logic.eq_refl Logic.eq_refl S3496 S3495 Logic.eq_refl Node.
 split;first exact Typ. split;first exact Size.
 rewrite Norm. unfold value_3492.
 rewrite V3496 V3495.
 reflexivity.
Qed.
Definition value_3488 (store:Store.t):bits:=if is_zero(Store.acc 3494%num store) then value_3492 store else value_3493 store.
Lemma field_3488 : TE.vtyp 3488%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 3488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 /\
 low 3(Store.acc 3488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=value_3488(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T3493 [S3493 V3493]]:=field_3493.
 have [T3492 [S3492 V3492]]:=field_3492.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3488%num ((@Emux VarOrder.T (@Eref VarOrder.T (3494%num)) (@Eref VarOrder.T (3493%num)) (@Eref VarOrder.T (3492%num)))) (NutProof.DUTMemoryCacheTransitionBindings.DUTMemoryCacheTransitionBindings.statement_by_index 11 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 3488%num 3494%num ((@Eref VarOrder.T (3493%num))) ((@Eref VarOrder.T (3492%num))) 3 3 3 (Store.acc 3493%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc 3492%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) 3
 Logic.eq_refl Logic.eq_refl T3493 T3492 Logic.eq_refl Logic.eq_refl S3493 S3492 Logic.eq_refl Node.
 split;first exact Typ. split;first exact Size.
 rewrite Norm. unfold value_3488.
 rewrite V3493 V3492.
 reflexivity.
Qed.
Definition value_3435 (store:Store.t):bits:=if is_zero(Store.acc 3490%num store) then value_3488 store else value_3489 store.
Lemma field_3435 : TE.vtyp 3435%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 3435%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 /\
 low 3(Store.acc 3435%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=value_3435(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [T3489 [S3489 V3489]]:=field_3489.
 have [T3488 [S3488 V3488]]:=field_3488.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3435%num ((@Emux VarOrder.T (@Eref VarOrder.T (3490%num)) (@Eref VarOrder.T (3489%num)) (@Eref VarOrder.T (3488%num)))) (NutProof.DUTMemoryCacheTransitionBindings.DUTMemoryCacheTransitionBindings.statement_by_index 12 Logic.eq_refl).
 have [Typ [Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 3435%num 3490%num ((@Eref VarOrder.T (3489%num))) ((@Eref VarOrder.T (3488%num))) 3 3 3 (Store.acc 3489%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc 3488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) 3
 Logic.eq_refl Logic.eq_refl T3489 T3488 Logic.eq_refl Logic.eq_refl S3489 S3488 Logic.eq_refl Node.
 split;first exact Typ. split;first exact Size.
 rewrite Norm. unfold value_3435.
 rewrite V3489 V3488.
 reflexivity.
Qed.
End Actual.
Print Assumptions field_3435.
End DUTMemoryCacheTransitionView.
