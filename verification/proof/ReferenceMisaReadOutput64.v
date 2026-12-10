From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceMisaReadHelpers ReferenceMisaReadGuards ReferenceMisaReadAddressMask ReferenceMisaReadData64 ReferenceMisaReadMask64.
Module ReferenceMisaReadOutput64.
Module C:=LoCircuit.LoCircuit.
Module L:=LoFirrtl.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module H:=ReferenceMisaReadHelpers.ReferenceMisaReadHelpers.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env Store.acc TE.vtyp.
(* Each actual-node equation is checked in its own small proof context.
   The only semantic premise is the original address769 selection. *)
Lemma value_21973 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (21973%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N21973:=H.node_at view 280 (21973%num) _ Logic.eq_refl.
 have N21974:=H.node_at view 174 (21974%num) _ Logic.eq_refl.
 have T21974:=H.typed64_at view 63 (21974%num) Logic.eq_refl.
 have W21974:=@H.node_width choices phase [::] te store (21974%num) _ 64 N21974 T21974.
 have E21974:=ReferenceMisaReadData64.ReferenceMisaReadData64.value_21974 view Address.
 have [Q21973 E21973]:=P.node_legacy choices phase [::] te store (21973%num) _ N21973 Logic.eq_refl.
 change (Store.acc (21973%num) store=C.fit (Fuint 64) (extract 63 0 (Store.acc (21974%num) store))) in E21973.
 rewrite (P.fit_at_width _ _ (size_extract 63 0 _)) H.extract63_0 in E21973.
 have Low21973:low 64 (Store.acc (21974%num) store)=Store.acc (21974%num) store by rewrite -W21974 low_size.
 rewrite Low21973 E21974 in E21973.
 exact E21973.
Qed.
Lemma value_21970 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (21970%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N14662:=H.node_at view 2 (14662%num) _ Logic.eq_refl.
 have N21970:=H.node_at view 281 (21970%num) _ Logic.eq_refl.
 have T14662:=H.typed64_at view 2 (14662%num) Logic.eq_refl.
 have T21972:=H.typed64_at view 129 (21972%num) Logic.eq_refl.
 have T21973:=H.typed64_at view 137 (21973%num) Logic.eq_refl.
 have W14662:=@H.node_width choices phase [::] te store (14662%num) _ 64 N14662 T14662.
 have E21972:=ReferenceMisaReadMask64.ReferenceMisaReadMask64.value_21972 view Address.
 have E21973:=value_21973 view Address.
 have [Q21970 E21970]:=P.node_legacy choices phase [::] te store (21970%num) _ N21970 Logic.eq_refl.
 cbn [L.type_of_fexpr] in E21970. rewrite T21973 T21972 in E21970.
 rewrite (H.and_value64 _ _ _ _ T21973 T21972) E21973 E21972 in E21970.
 have Mask21970:=andB1 (Store.acc (14662%num) store). rewrite W14662 in Mask21970.
 rewrite Mask21970 (P.fit_at_width _ _ W14662) in E21970.
 exact E21970.
Qed.
Lemma value_21965 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (21965%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N21965:=H.node_at view 282 (21965%num) _ Logic.eq_refl.
 have N21970:=H.node_at view 281 (21970%num) _ Logic.eq_refl.
 have T21970:=H.typed64_at view 138 (21970%num) Logic.eq_refl.
 have W21970:=@H.node_width choices phase [::] te store (21970%num) _ 64 N21970 T21970.
 have E21971:=ReferenceMisaReadAddressMask.ReferenceMisaReadAddressMask.value_21971 view Address.
 have E21970:=value_21970 view Address.
 have [Q21965 E21965]:=P.node_legacy choices phase [::] te store (21965%num) _ N21965 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E21965.
 cbn [L.type_of_fexpr] in E21965.
 rewrite T21970 in E21965.
 rewrite !zext0 E21971 H.zero_singleton negbK in E21965.
 change (Store.acc (21965%num) store=C.fit (Fuint 64) (Store.acc (21970%num) store)) in E21965.
 rewrite (P.fit_at_width _ _ W21970) E21970 in E21965.
 exact E21965.
Qed.
Lemma value_21963 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (21963%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N21963:=H.node_at view 284 (21963%num) _ Logic.eq_refl.
 have N21965:=H.node_at view 282 (21965%num) _ Logic.eq_refl.
 have T21965:=H.typed64_at view 139 (21965%num) Logic.eq_refl.
 have T21966:=H.typed64_at view 140 (21966%num) Logic.eq_refl.
 have W21965:=@H.node_width choices phase [::] te store (21965%num) _ 64 N21965 T21965.
 have E21967:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_21967 view Address.
 have E21965:=value_21965 view Address.
 have [Q21963 E21963]:=P.node_legacy choices phase [::] te store (21963%num) _ N21963 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E21963.
 cbn [L.type_of_fexpr] in E21963.
 rewrite T21966 T21965 in E21963.
 rewrite !zext0 E21967 H.zero_singleton negbK in E21963.
 change (Store.acc (21963%num) store=C.fit (Fuint 64) (Store.acc (21965%num) store)) in E21963.
 rewrite (P.fit_at_width _ _ W21965) E21965 in E21963.
 exact E21963.
Qed.
Print Assumptions value_21963.
End ReferenceMisaReadOutput64.
