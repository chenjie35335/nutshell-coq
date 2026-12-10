From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTMemoryRequestPipelineTransitionBindings DecoderPriorityProjection ActualRegisterLane.
Module DUTMemoryRequestPipelineTransitionView.
Module B:=DUTMemoryRequestPipelineTransitionBindings.DUTMemoryRequestPipelineTransitionBindings.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Definition value_3566(store:Store.t):bits:=Store.acc 3566%num store.
Definition value_3554(store:Store.t):bits:=Store.acc 3554%num store.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Hypothesis Size3566:size(Store.acc 3566%num(L.lane_store view))= 1.
Lemma field_3566 :TE.vtyp 3566%num(V.view_types view)=Fuint 1 /\
 size(Store.acc 3566%num(L.lane_store view))= 1 /\
 low 1(Store.acc 3566%num(L.lane_store view))=value_3566(L.lane_store view).
Proof.
 split.
 - apply B.wire_type. cbn[B.wires List.In];tauto.
 - split;first exact Size3566. have Low:=low_size(Store.acc 3566%num(L.lane_store view)). by rewrite Size3566 in Low.
Qed.
Hypothesis Size3554:size(Store.acc 3554%num(L.lane_store view))= 1.
Lemma field_3554 :TE.vtyp 3554%num(V.view_types view)=Fuint 1 /\
 size(Store.acc 3554%num(L.lane_store view))= 1 /\
 low 1(Store.acc 3554%num(L.lane_store view))=value_3554(L.lane_store view).
Proof.
 split.
 - apply B.wire_type. cbn[B.wires List.In];tauto.
 - split;first exact Size3554. have Low:=low_size(Store.acc 3554%num(L.lane_store view)). by rewrite Size3554 in Low.
Qed.
Definition value_3728(store:Store.t):bits:=if is_zero(Store.acc 3731%num store)then value_3566 store else low 1([:: false]).
Lemma field_3728:TE.vtyp 3728%num(V.view_types view)=Fuint 1 /\
 size(Store.acc 3728%num(L.lane_store view))= 1 /\
 low 1(Store.acc 3728%num(L.lane_store view))=value_3728(L.lane_store view).
Proof.
 have [T3566[S3566 V3566]]:=field_3566.
 have Node:=V.view_nodes view 3728%num((@Emux VarOrder.T (@Eref VarOrder.T (3731%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (3566%num))))(B.statement_by_index 0 Logic.eq_refl).
 have [Typ[Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::](V.view_types view)(L.lane_store view)3728%num 3731%num((@Econst VarOrder.T (Fuint 1) [:: false]))((@Eref VarOrder.T (3566%num)))1 1 1([:: false])(Store.acc 3566%num(L.lane_store view))1
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T3566 Logic.eq_refl Logic.eq_refl Logic.eq_refl S3566 Logic.eq_refl Node.
 split;first exact Typ. split;first exact Size.
 rewrite Norm. unfold value_3728.
 rewrite V3566.
 reflexivity.
Qed.
Definition value_3727(store:Store.t):bits:=if is_zero(Store.acc 3729%num store)then value_3728 store else low 1([:: true]).
Lemma field_3727:TE.vtyp 3727%num(V.view_types view)=Fuint 1 /\
 size(Store.acc 3727%num(L.lane_store view))= 1 /\
 low 1(Store.acc 3727%num(L.lane_store view))=value_3727(L.lane_store view).
Proof.
 have [T3728[S3728 V3728]]:=field_3728.
 have Node:=V.view_nodes view 3727%num((@Emux VarOrder.T (@Eref VarOrder.T (3729%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (3728%num))))(B.statement_by_index 1 Logic.eq_refl).
 have [Typ[Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::](V.view_types view)(L.lane_store view)3727%num 3729%num((@Econst VarOrder.T (Fuint 1) [:: true]))((@Eref VarOrder.T (3728%num)))1 1 1([:: true])(Store.acc 3728%num(L.lane_store view))1
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T3728 Logic.eq_refl Logic.eq_refl Logic.eq_refl S3728 Logic.eq_refl Node.
 split;first exact Typ. split;first exact Size.
 rewrite Norm. unfold value_3727.
 rewrite V3728.
 reflexivity.
Qed.
Definition value_3565(store:Store.t):bits:=if is_zero(Store.acc 76%num store)then value_3727 store else low 1([:: false]).
Lemma field_3565:TE.vtyp 3565%num(V.view_types view)=Fuint 1 /\
 size(Store.acc 3565%num(L.lane_store view))= 1 /\
 low 1(Store.acc 3565%num(L.lane_store view))=value_3565(L.lane_store view).
Proof.
 have [T3727[S3727 V3727]]:=field_3727.
 have Node:=V.view_nodes view 3565%num((@Emux VarOrder.T (@Eref VarOrder.T (76%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (3727%num))))(B.statement_by_index 2 Logic.eq_refl).
 have [Typ[Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::](V.view_types view)(L.lane_store view)3565%num 76%num((@Econst VarOrder.T (Fuint 1) [:: false]))((@Eref VarOrder.T (3727%num)))1 1 1([:: false])(Store.acc 3727%num(L.lane_store view))1
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T3727 Logic.eq_refl Logic.eq_refl Logic.eq_refl S3727 Logic.eq_refl Node.
 split;first exact Typ. split;first exact Size.
 rewrite Norm. unfold value_3565.
 rewrite V3727.
 reflexivity.
Qed.
Definition value_3723(store:Store.t):bits:=if is_zero(Store.acc 3725%num store)then value_3554 store else low 1([:: false]).
Lemma field_3723:TE.vtyp 3723%num(V.view_types view)=Fuint 1 /\
 size(Store.acc 3723%num(L.lane_store view))= 1 /\
 low 1(Store.acc 3723%num(L.lane_store view))=value_3723(L.lane_store view).
Proof.
 have [T3554[S3554 V3554]]:=field_3554.
 have Node:=V.view_nodes view 3723%num((@Emux VarOrder.T (@Eref VarOrder.T (3725%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (3554%num))))(B.statement_by_index 3 Logic.eq_refl).
 have [Typ[Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::](V.view_types view)(L.lane_store view)3723%num 3725%num((@Econst VarOrder.T (Fuint 1) [:: false]))((@Eref VarOrder.T (3554%num)))1 1 1([:: false])(Store.acc 3554%num(L.lane_store view))1
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T3554 Logic.eq_refl Logic.eq_refl Logic.eq_refl S3554 Logic.eq_refl Node.
 split;first exact Typ. split;first exact Size.
 rewrite Norm. unfold value_3723.
 rewrite V3554.
 reflexivity.
Qed.
Definition value_3722(store:Store.t):bits:=if is_zero(Store.acc 3724%num store)then value_3723 store else low 1([:: true]).
Lemma field_3722:TE.vtyp 3722%num(V.view_types view)=Fuint 1 /\
 size(Store.acc 3722%num(L.lane_store view))= 1 /\
 low 1(Store.acc 3722%num(L.lane_store view))=value_3722(L.lane_store view).
Proof.
 have [T3723[S3723 V3723]]:=field_3723.
 have Node:=V.view_nodes view 3722%num((@Emux VarOrder.T (@Eref VarOrder.T (3724%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (3723%num))))(B.statement_by_index 4 Logic.eq_refl).
 have [Typ[Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::](V.view_types view)(L.lane_store view)3722%num 3724%num((@Econst VarOrder.T (Fuint 1) [:: true]))((@Eref VarOrder.T (3723%num)))1 1 1([:: true])(Store.acc 3723%num(L.lane_store view))1
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T3723 Logic.eq_refl Logic.eq_refl Logic.eq_refl S3723 Logic.eq_refl Node.
 split;first exact Typ. split;first exact Size.
 rewrite Norm. unfold value_3722.
 rewrite V3723.
 reflexivity.
Qed.
Definition value_3553(store:Store.t):bits:=if is_zero(Store.acc 76%num store)then value_3722 store else low 1([:: false]).
Lemma field_3553:TE.vtyp 3553%num(V.view_types view)=Fuint 1 /\
 size(Store.acc 3553%num(L.lane_store view))= 1 /\
 low 1(Store.acc 3553%num(L.lane_store view))=value_3553(L.lane_store view).
Proof.
 have [T3722[S3722 V3722]]:=field_3722.
 have Node:=V.view_nodes view 3553%num((@Emux VarOrder.T (@Eref VarOrder.T (76%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (3722%num))))(B.statement_by_index 5 Logic.eq_refl).
 have [Typ[Size Norm]]:=DecoderPriorityProjection.DecoderPriorityProjection.mux_low choices phase [::](V.view_types view)(L.lane_store view)3553%num 76%num((@Econst VarOrder.T (Fuint 1) [:: false]))((@Eref VarOrder.T (3722%num)))1 1 1([:: false])(Store.acc 3722%num(L.lane_store view))1
 Logic.eq_refl Logic.eq_refl Logic.eq_refl T3722 Logic.eq_refl Logic.eq_refl Logic.eq_refl S3722 Logic.eq_refl Node.
 split;first exact Typ. split;first exact Size.
 rewrite Norm. unfold value_3553.
 rewrite V3722.
 reflexivity.
Qed.
End Actual.
Print Assumptions field_3565.
Print Assumptions field_3553.
End DUTMemoryRequestPipelineTransitionView.
