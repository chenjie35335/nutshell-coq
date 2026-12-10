From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceMisaReadHelpers ReferenceMisaReadGuards.
Module ReferenceMisaReadMask64.
Module C:=LoCircuit.LoCircuit.
Module L:=LoFirrtl.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module H:=ReferenceMisaReadHelpers.ReferenceMisaReadHelpers.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env Store.acc TE.vtyp.
(* Each actual-node equation is checked in its own small proof context.
   The only semantic premise is the original address769 selection. *)
Lemma value_22082 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22082%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22082:=H.node_at view 235 (22082%num) _ Logic.eq_refl.
 have [Q22082 E22082]:=P.node_legacy choices phase [::] te store (22082%num) _ N22082 Logic.eq_refl.
 change (Store.acc (22082%num) store=(ones 64)) in E22082.
 exact E22082.
Qed.
Lemma value_22079 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22079%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22079:=H.node_at view 236 (22079%num) _ Logic.eq_refl.
 have N22082:=H.node_at view 235 (22082%num) _ Logic.eq_refl.
 have T22082:=H.typed64_at view 95 (22082%num) Logic.eq_refl.
 have W22082:=@H.node_width choices phase [::] te store (22082%num) _ 64 N22082 T22082.
 have E22083:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22083 view Address.
 have E22082:=value_22082 view Address.
 have [Q22079 E22079]:=P.node_legacy choices phase [::] te store (22079%num) _ N22079 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22079.
 cbn [L.type_of_fexpr] in E22079.
 rewrite T22082 in E22079.
 rewrite !zext0 E22083 H.zero_singleton negbK in E22079.
 change (Store.acc (22079%num) store=C.fit (Fuint 64) (Store.acc (22082%num) store)) in E22079.
 rewrite (P.fit_at_width _ _ W22082) E22082 in E22079.
 exact E22079.
Qed.
Lemma value_22076 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22076%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22076:=H.node_at view 237 (22076%num) _ Logic.eq_refl.
 have N22079:=H.node_at view 236 (22079%num) _ Logic.eq_refl.
 have T22079:=H.typed64_at view 96 (22079%num) Logic.eq_refl.
 have T22080:=H.typed64_at view 94 (22080%num) Logic.eq_refl.
 have W22079:=@H.node_width choices phase [::] te store (22079%num) _ 64 N22079 T22079.
 have E22081:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22081 view Address.
 have E22079:=value_22079 view Address.
 have [Q22076 E22076]:=P.node_legacy choices phase [::] te store (22076%num) _ N22076 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22076.
 cbn [L.type_of_fexpr] in E22076.
 rewrite T22080 T22079 in E22076.
 rewrite !zext0 E22081 H.zero_singleton negbK in E22076.
 change (Store.acc (22076%num) store=C.fit (Fuint 64) (Store.acc (22079%num) store)) in E22076.
 rewrite (P.fit_at_width _ _ W22079) E22079 in E22076.
 exact E22076.
Qed.
Lemma value_22073 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22073%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22073:=H.node_at view 238 (22073%num) _ Logic.eq_refl.
 have N22076:=H.node_at view 237 (22076%num) _ Logic.eq_refl.
 have T22076:=H.typed64_at view 97 (22076%num) Logic.eq_refl.
 have T22077:=H.typed64_at view 93 (22077%num) Logic.eq_refl.
 have W22076:=@H.node_width choices phase [::] te store (22076%num) _ 64 N22076 T22076.
 have E22078:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22078 view Address.
 have E22076:=value_22076 view Address.
 have [Q22073 E22073]:=P.node_legacy choices phase [::] te store (22073%num) _ N22073 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22073.
 cbn [L.type_of_fexpr] in E22073.
 rewrite T22077 T22076 in E22073.
 rewrite !zext0 E22078 H.zero_singleton negbK in E22073.
 change (Store.acc (22073%num) store=C.fit (Fuint 64) (Store.acc (22076%num) store)) in E22073.
 rewrite (P.fit_at_width _ _ W22076) E22076 in E22073.
 exact E22073.
Qed.
Lemma value_22070 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22070%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22070:=H.node_at view 239 (22070%num) _ Logic.eq_refl.
 have N22073:=H.node_at view 238 (22073%num) _ Logic.eq_refl.
 have T22073:=H.typed64_at view 98 (22073%num) Logic.eq_refl.
 have T22074:=H.typed64_at view 92 (22074%num) Logic.eq_refl.
 have W22073:=@H.node_width choices phase [::] te store (22073%num) _ 64 N22073 T22073.
 have E22075:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22075 view Address.
 have E22073:=value_22073 view Address.
 have [Q22070 E22070]:=P.node_legacy choices phase [::] te store (22070%num) _ N22070 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22070.
 cbn [L.type_of_fexpr] in E22070.
 rewrite T22074 T22073 in E22070.
 rewrite !zext0 E22075 H.zero_singleton negbK in E22070.
 change (Store.acc (22070%num) store=C.fit (Fuint 64) (Store.acc (22073%num) store)) in E22070.
 rewrite (P.fit_at_width _ _ W22073) E22073 in E22070.
 exact E22070.
Qed.
Lemma value_22067 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22067%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22067:=H.node_at view 240 (22067%num) _ Logic.eq_refl.
 have N22070:=H.node_at view 239 (22070%num) _ Logic.eq_refl.
 have T22070:=H.typed64_at view 99 (22070%num) Logic.eq_refl.
 have T22071:=H.typed64_at view 91 (22071%num) Logic.eq_refl.
 have W22070:=@H.node_width choices phase [::] te store (22070%num) _ 64 N22070 T22070.
 have E22072:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22072 view Address.
 have E22070:=value_22070 view Address.
 have [Q22067 E22067]:=P.node_legacy choices phase [::] te store (22067%num) _ N22067 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22067.
 cbn [L.type_of_fexpr] in E22067.
 rewrite T22071 T22070 in E22067.
 rewrite !zext0 E22072 H.zero_singleton negbK in E22067.
 change (Store.acc (22067%num) store=C.fit (Fuint 64) (Store.acc (22070%num) store)) in E22067.
 rewrite (P.fit_at_width _ _ W22070) E22070 in E22067.
 exact E22067.
Qed.
Lemma value_22064 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22064%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22064:=H.node_at view 241 (22064%num) _ Logic.eq_refl.
 have N22067:=H.node_at view 240 (22067%num) _ Logic.eq_refl.
 have T22067:=H.typed64_at view 100 (22067%num) Logic.eq_refl.
 have T22068:=H.typed64_at view 90 (22068%num) Logic.eq_refl.
 have W22067:=@H.node_width choices phase [::] te store (22067%num) _ 64 N22067 T22067.
 have E22069:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22069 view Address.
 have E22067:=value_22067 view Address.
 have [Q22064 E22064]:=P.node_legacy choices phase [::] te store (22064%num) _ N22064 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22064.
 cbn [L.type_of_fexpr] in E22064.
 rewrite T22068 T22067 in E22064.
 rewrite !zext0 E22069 H.zero_singleton negbK in E22064.
 change (Store.acc (22064%num) store=C.fit (Fuint 64) (Store.acc (22067%num) store)) in E22064.
 rewrite (P.fit_at_width _ _ W22067) E22067 in E22064.
 exact E22064.
Qed.
Lemma value_22061 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22061%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22061:=H.node_at view 242 (22061%num) _ Logic.eq_refl.
 have N22064:=H.node_at view 241 (22064%num) _ Logic.eq_refl.
 have T22064:=H.typed64_at view 101 (22064%num) Logic.eq_refl.
 have T22065:=H.typed64_at view 89 (22065%num) Logic.eq_refl.
 have W22064:=@H.node_width choices phase [::] te store (22064%num) _ 64 N22064 T22064.
 have E22066:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22066 view Address.
 have E22064:=value_22064 view Address.
 have [Q22061 E22061]:=P.node_legacy choices phase [::] te store (22061%num) _ N22061 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22061.
 cbn [L.type_of_fexpr] in E22061.
 rewrite T22065 T22064 in E22061.
 rewrite !zext0 E22066 H.zero_singleton negbK in E22061.
 change (Store.acc (22061%num) store=C.fit (Fuint 64) (Store.acc (22064%num) store)) in E22061.
 rewrite (P.fit_at_width _ _ W22064) E22064 in E22061.
 exact E22061.
Qed.
Lemma value_22058 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22058%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22058:=H.node_at view 243 (22058%num) _ Logic.eq_refl.
 have N22061:=H.node_at view 242 (22061%num) _ Logic.eq_refl.
 have T22061:=H.typed64_at view 102 (22061%num) Logic.eq_refl.
 have T22062:=H.typed64_at view 88 (22062%num) Logic.eq_refl.
 have W22061:=@H.node_width choices phase [::] te store (22061%num) _ 64 N22061 T22061.
 have E22063:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22063 view Address.
 have E22061:=value_22061 view Address.
 have [Q22058 E22058]:=P.node_legacy choices phase [::] te store (22058%num) _ N22058 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22058.
 cbn [L.type_of_fexpr] in E22058.
 rewrite T22062 T22061 in E22058.
 rewrite !zext0 E22063 H.zero_singleton negbK in E22058.
 change (Store.acc (22058%num) store=C.fit (Fuint 64) (Store.acc (22061%num) store)) in E22058.
 rewrite (P.fit_at_width _ _ W22061) E22061 in E22058.
 exact E22058.
Qed.
Lemma value_22055 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22055%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22055:=H.node_at view 244 (22055%num) _ Logic.eq_refl.
 have N22058:=H.node_at view 243 (22058%num) _ Logic.eq_refl.
 have T22058:=H.typed64_at view 103 (22058%num) Logic.eq_refl.
 have T22059:=H.typed64_at view 87 (22059%num) Logic.eq_refl.
 have W22058:=@H.node_width choices phase [::] te store (22058%num) _ 64 N22058 T22058.
 have E22060:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22060 view Address.
 have E22058:=value_22058 view Address.
 have [Q22055 E22055]:=P.node_legacy choices phase [::] te store (22055%num) _ N22055 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22055.
 cbn [L.type_of_fexpr] in E22055.
 rewrite T22059 T22058 in E22055.
 rewrite !zext0 E22060 H.zero_singleton negbK in E22055.
 change (Store.acc (22055%num) store=C.fit (Fuint 64) (Store.acc (22058%num) store)) in E22055.
 rewrite (P.fit_at_width _ _ W22058) E22058 in E22055.
 exact E22055.
Qed.
Lemma value_22052 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22052%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22052:=H.node_at view 245 (22052%num) _ Logic.eq_refl.
 have N22055:=H.node_at view 244 (22055%num) _ Logic.eq_refl.
 have T22055:=H.typed64_at view 104 (22055%num) Logic.eq_refl.
 have T22056:=H.typed64_at view 86 (22056%num) Logic.eq_refl.
 have W22055:=@H.node_width choices phase [::] te store (22055%num) _ 64 N22055 T22055.
 have E22057:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22057 view Address.
 have E22055:=value_22055 view Address.
 have [Q22052 E22052]:=P.node_legacy choices phase [::] te store (22052%num) _ N22052 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22052.
 cbn [L.type_of_fexpr] in E22052.
 rewrite T22056 T22055 in E22052.
 rewrite !zext0 E22057 H.zero_singleton negbK in E22052.
 change (Store.acc (22052%num) store=C.fit (Fuint 64) (Store.acc (22055%num) store)) in E22052.
 rewrite (P.fit_at_width _ _ W22055) E22055 in E22052.
 exact E22052.
Qed.
Lemma value_22049 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22049%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22049:=H.node_at view 246 (22049%num) _ Logic.eq_refl.
 have N22052:=H.node_at view 245 (22052%num) _ Logic.eq_refl.
 have T22052:=H.typed64_at view 105 (22052%num) Logic.eq_refl.
 have T22053:=H.typed64_at view 85 (22053%num) Logic.eq_refl.
 have W22052:=@H.node_width choices phase [::] te store (22052%num) _ 64 N22052 T22052.
 have E22054:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22054 view Address.
 have E22052:=value_22052 view Address.
 have [Q22049 E22049]:=P.node_legacy choices phase [::] te store (22049%num) _ N22049 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22049.
 cbn [L.type_of_fexpr] in E22049.
 rewrite T22053 T22052 in E22049.
 rewrite !zext0 E22054 H.zero_singleton negbK in E22049.
 change (Store.acc (22049%num) store=C.fit (Fuint 64) (Store.acc (22052%num) store)) in E22049.
 rewrite (P.fit_at_width _ _ W22052) E22052 in E22049.
 exact E22049.
Qed.
Lemma value_22046 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22046%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22046:=H.node_at view 247 (22046%num) _ Logic.eq_refl.
 have N22049:=H.node_at view 246 (22049%num) _ Logic.eq_refl.
 have T22049:=H.typed64_at view 106 (22049%num) Logic.eq_refl.
 have T22050:=H.typed64_at view 84 (22050%num) Logic.eq_refl.
 have W22049:=@H.node_width choices phase [::] te store (22049%num) _ 64 N22049 T22049.
 have E22051:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22051 view Address.
 have E22049:=value_22049 view Address.
 have [Q22046 E22046]:=P.node_legacy choices phase [::] te store (22046%num) _ N22046 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22046.
 cbn [L.type_of_fexpr] in E22046.
 rewrite T22050 T22049 in E22046.
 rewrite !zext0 E22051 H.zero_singleton negbK in E22046.
 change (Store.acc (22046%num) store=C.fit (Fuint 64) (Store.acc (22049%num) store)) in E22046.
 rewrite (P.fit_at_width _ _ W22049) E22049 in E22046.
 exact E22046.
Qed.
Lemma value_22043 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22043%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22043:=H.node_at view 248 (22043%num) _ Logic.eq_refl.
 have N22046:=H.node_at view 247 (22046%num) _ Logic.eq_refl.
 have T22046:=H.typed64_at view 107 (22046%num) Logic.eq_refl.
 have T22047:=H.typed64_at view 83 (22047%num) Logic.eq_refl.
 have W22046:=@H.node_width choices phase [::] te store (22046%num) _ 64 N22046 T22046.
 have E22048:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22048 view Address.
 have E22046:=value_22046 view Address.
 have [Q22043 E22043]:=P.node_legacy choices phase [::] te store (22043%num) _ N22043 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22043.
 cbn [L.type_of_fexpr] in E22043.
 rewrite T22047 T22046 in E22043.
 rewrite !zext0 E22048 H.zero_singleton negbK in E22043.
 change (Store.acc (22043%num) store=C.fit (Fuint 64) (Store.acc (22046%num) store)) in E22043.
 rewrite (P.fit_at_width _ _ W22046) E22046 in E22043.
 exact E22043.
Qed.
Lemma value_22040 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22040%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22040:=H.node_at view 249 (22040%num) _ Logic.eq_refl.
 have N22043:=H.node_at view 248 (22043%num) _ Logic.eq_refl.
 have T22043:=H.typed64_at view 108 (22043%num) Logic.eq_refl.
 have T22044:=H.typed64_at view 82 (22044%num) Logic.eq_refl.
 have W22043:=@H.node_width choices phase [::] te store (22043%num) _ 64 N22043 T22043.
 have E22045:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22045 view Address.
 have E22043:=value_22043 view Address.
 have [Q22040 E22040]:=P.node_legacy choices phase [::] te store (22040%num) _ N22040 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22040.
 cbn [L.type_of_fexpr] in E22040.
 rewrite T22044 T22043 in E22040.
 rewrite !zext0 E22045 H.zero_singleton negbK in E22040.
 change (Store.acc (22040%num) store=C.fit (Fuint 64) (Store.acc (22043%num) store)) in E22040.
 rewrite (P.fit_at_width _ _ W22043) E22043 in E22040.
 exact E22040.
Qed.
Lemma value_22037 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22037%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22037:=H.node_at view 250 (22037%num) _ Logic.eq_refl.
 have N22040:=H.node_at view 249 (22040%num) _ Logic.eq_refl.
 have T22040:=H.typed64_at view 109 (22040%num) Logic.eq_refl.
 have T22041:=H.typed64_at view 81 (22041%num) Logic.eq_refl.
 have W22040:=@H.node_width choices phase [::] te store (22040%num) _ 64 N22040 T22040.
 have E22042:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22042 view Address.
 have E22040:=value_22040 view Address.
 have [Q22037 E22037]:=P.node_legacy choices phase [::] te store (22037%num) _ N22037 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22037.
 cbn [L.type_of_fexpr] in E22037.
 rewrite T22041 T22040 in E22037.
 rewrite !zext0 E22042 H.zero_singleton negbK in E22037.
 change (Store.acc (22037%num) store=C.fit (Fuint 64) (Store.acc (22040%num) store)) in E22037.
 rewrite (P.fit_at_width _ _ W22040) E22040 in E22037.
 exact E22037.
Qed.
Lemma value_22034 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22034%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22034:=H.node_at view 251 (22034%num) _ Logic.eq_refl.
 have N22037:=H.node_at view 250 (22037%num) _ Logic.eq_refl.
 have T22037:=H.typed64_at view 110 (22037%num) Logic.eq_refl.
 have T22038:=H.typed64_at view 80 (22038%num) Logic.eq_refl.
 have W22037:=@H.node_width choices phase [::] te store (22037%num) _ 64 N22037 T22037.
 have E22039:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22039 view Address.
 have E22037:=value_22037 view Address.
 have [Q22034 E22034]:=P.node_legacy choices phase [::] te store (22034%num) _ N22034 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22034.
 cbn [L.type_of_fexpr] in E22034.
 rewrite T22038 T22037 in E22034.
 rewrite !zext0 E22039 H.zero_singleton negbK in E22034.
 change (Store.acc (22034%num) store=C.fit (Fuint 64) (Store.acc (22037%num) store)) in E22034.
 rewrite (P.fit_at_width _ _ W22037) E22037 in E22034.
 exact E22034.
Qed.
Lemma value_22031 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22031%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22031:=H.node_at view 252 (22031%num) _ Logic.eq_refl.
 have N22034:=H.node_at view 251 (22034%num) _ Logic.eq_refl.
 have T22034:=H.typed64_at view 111 (22034%num) Logic.eq_refl.
 have T22035:=H.typed64_at view 79 (22035%num) Logic.eq_refl.
 have W22034:=@H.node_width choices phase [::] te store (22034%num) _ 64 N22034 T22034.
 have E22036:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22036 view Address.
 have E22034:=value_22034 view Address.
 have [Q22031 E22031]:=P.node_legacy choices phase [::] te store (22031%num) _ N22031 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22031.
 cbn [L.type_of_fexpr] in E22031.
 rewrite T22035 T22034 in E22031.
 rewrite !zext0 E22036 H.zero_singleton negbK in E22031.
 change (Store.acc (22031%num) store=C.fit (Fuint 64) (Store.acc (22034%num) store)) in E22031.
 rewrite (P.fit_at_width _ _ W22034) E22034 in E22031.
 exact E22031.
Qed.
Lemma value_22028 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22028%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22028:=H.node_at view 253 (22028%num) _ Logic.eq_refl.
 have N22031:=H.node_at view 252 (22031%num) _ Logic.eq_refl.
 have T22031:=H.typed64_at view 112 (22031%num) Logic.eq_refl.
 have T22032:=H.typed64_at view 78 (22032%num) Logic.eq_refl.
 have W22031:=@H.node_width choices phase [::] te store (22031%num) _ 64 N22031 T22031.
 have E22033:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22033 view Address.
 have E22031:=value_22031 view Address.
 have [Q22028 E22028]:=P.node_legacy choices phase [::] te store (22028%num) _ N22028 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22028.
 cbn [L.type_of_fexpr] in E22028.
 rewrite T22032 T22031 in E22028.
 rewrite !zext0 E22033 H.zero_singleton negbK in E22028.
 change (Store.acc (22028%num) store=C.fit (Fuint 64) (Store.acc (22031%num) store)) in E22028.
 rewrite (P.fit_at_width _ _ W22031) E22031 in E22028.
 exact E22028.
Qed.
Lemma value_22025 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22025%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22025:=H.node_at view 254 (22025%num) _ Logic.eq_refl.
 have N22028:=H.node_at view 253 (22028%num) _ Logic.eq_refl.
 have T22028:=H.typed64_at view 113 (22028%num) Logic.eq_refl.
 have T22029:=H.typed64_at view 77 (22029%num) Logic.eq_refl.
 have W22028:=@H.node_width choices phase [::] te store (22028%num) _ 64 N22028 T22028.
 have E22030:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22030 view Address.
 have E22028:=value_22028 view Address.
 have [Q22025 E22025]:=P.node_legacy choices phase [::] te store (22025%num) _ N22025 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22025.
 cbn [L.type_of_fexpr] in E22025.
 rewrite T22029 T22028 in E22025.
 rewrite !zext0 E22030 H.zero_singleton negbK in E22025.
 change (Store.acc (22025%num) store=C.fit (Fuint 64) (Store.acc (22028%num) store)) in E22025.
 rewrite (P.fit_at_width _ _ W22028) E22028 in E22025.
 exact E22025.
Qed.
Lemma value_22022 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22022%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22022:=H.node_at view 255 (22022%num) _ Logic.eq_refl.
 have N22025:=H.node_at view 254 (22025%num) _ Logic.eq_refl.
 have T22025:=H.typed64_at view 114 (22025%num) Logic.eq_refl.
 have T22026:=H.typed64_at view 76 (22026%num) Logic.eq_refl.
 have W22025:=@H.node_width choices phase [::] te store (22025%num) _ 64 N22025 T22025.
 have E22027:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22027 view Address.
 have E22025:=value_22025 view Address.
 have [Q22022 E22022]:=P.node_legacy choices phase [::] te store (22022%num) _ N22022 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22022.
 cbn [L.type_of_fexpr] in E22022.
 rewrite T22026 T22025 in E22022.
 rewrite !zext0 E22027 H.zero_singleton negbK in E22022.
 change (Store.acc (22022%num) store=C.fit (Fuint 64) (Store.acc (22025%num) store)) in E22022.
 rewrite (P.fit_at_width _ _ W22025) E22025 in E22022.
 exact E22022.
Qed.
Lemma value_22019 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22019%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22019:=H.node_at view 256 (22019%num) _ Logic.eq_refl.
 have N22022:=H.node_at view 255 (22022%num) _ Logic.eq_refl.
 have T22022:=H.typed64_at view 115 (22022%num) Logic.eq_refl.
 have T22023:=H.typed64_at view 75 (22023%num) Logic.eq_refl.
 have W22022:=@H.node_width choices phase [::] te store (22022%num) _ 64 N22022 T22022.
 have E22024:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22024 view Address.
 have E22022:=value_22022 view Address.
 have [Q22019 E22019]:=P.node_legacy choices phase [::] te store (22019%num) _ N22019 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22019.
 cbn [L.type_of_fexpr] in E22019.
 rewrite T22023 T22022 in E22019.
 rewrite !zext0 E22024 H.zero_singleton negbK in E22019.
 change (Store.acc (22019%num) store=C.fit (Fuint 64) (Store.acc (22022%num) store)) in E22019.
 rewrite (P.fit_at_width _ _ W22022) E22022 in E22019.
 exact E22019.
Qed.
Lemma value_22017 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22017%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22017:=H.node_at view 257 (22017%num) _ Logic.eq_refl.
 have N22019:=H.node_at view 256 (22019%num) _ Logic.eq_refl.
 have T22019:=H.typed64_at view 116 (22019%num) Logic.eq_refl.
 have T22020:=H.typed64_at view 74 (22020%num) Logic.eq_refl.
 have W22019:=@H.node_width choices phase [::] te store (22019%num) _ 64 N22019 T22019.
 have E22021:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22021 view Address.
 have E22019:=value_22019 view Address.
 have [Q22017 E22017]:=P.node_legacy choices phase [::] te store (22017%num) _ N22017 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22017.
 cbn [L.type_of_fexpr] in E22017.
 rewrite T22020 T22019 in E22017.
 rewrite !zext0 E22021 H.zero_singleton negbK in E22017.
 change (Store.acc (22017%num) store=C.fit (Fuint 64) (Store.acc (22019%num) store)) in E22017.
 rewrite (P.fit_at_width _ _ W22019) E22019 in E22017.
 exact E22017.
Qed.
Lemma value_22015 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22015%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22015:=H.node_at view 258 (22015%num) _ Logic.eq_refl.
 have N22017:=H.node_at view 257 (22017%num) _ Logic.eq_refl.
 have T22017:=H.typed64_at view 117 (22017%num) Logic.eq_refl.
 have W22017:=@H.node_width choices phase [::] te store (22017%num) _ 64 N22017 T22017.
 have E22018:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22018 view Address.
 have E22017:=value_22017 view Address.
 have [Q22015 E22015]:=P.node_legacy choices phase [::] te store (22015%num) _ N22015 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22015.
 cbn [L.type_of_fexpr] in E22015.
 rewrite T22017 in E22015.
 rewrite !zext0 E22018 H.zero_singleton negbK in E22015.
 change (Store.acc (22015%num) store=C.fit (Fuint 64) (Store.acc (22017%num) store)) in E22015.
 rewrite (P.fit_at_width _ _ W22017) E22017 in E22015.
 exact E22015.
Qed.
Lemma value_22012 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22012%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22012:=H.node_at view 259 (22012%num) _ Logic.eq_refl.
 have N22015:=H.node_at view 258 (22015%num) _ Logic.eq_refl.
 have T22015:=H.typed64_at view 118 (22015%num) Logic.eq_refl.
 have W22015:=@H.node_width choices phase [::] te store (22015%num) _ 64 N22015 T22015.
 have E22016:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22016 view Address.
 have E22015:=value_22015 view Address.
 have [Q22012 E22012]:=P.node_legacy choices phase [::] te store (22012%num) _ N22012 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22012.
 cbn [L.type_of_fexpr] in E22012.
 rewrite T22015 in E22012.
 rewrite !zext0 E22016 H.zero_singleton negbK in E22012.
 change (Store.acc (22012%num) store=C.fit (Fuint 64) (Store.acc (22015%num) store)) in E22012.
 rewrite (P.fit_at_width _ _ W22015) E22015 in E22012.
 exact E22012.
Qed.
Lemma value_22009 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22009%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22009:=H.node_at view 260 (22009%num) _ Logic.eq_refl.
 have N22012:=H.node_at view 259 (22012%num) _ Logic.eq_refl.
 have T22012:=H.typed64_at view 119 (22012%num) Logic.eq_refl.
 have T22013:=H.typed64_at view 73 (22013%num) Logic.eq_refl.
 have W22012:=@H.node_width choices phase [::] te store (22012%num) _ 64 N22012 T22012.
 have E22014:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22014 view Address.
 have E22012:=value_22012 view Address.
 have [Q22009 E22009]:=P.node_legacy choices phase [::] te store (22009%num) _ N22009 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22009.
 cbn [L.type_of_fexpr] in E22009.
 rewrite T22013 T22012 in E22009.
 rewrite !zext0 E22014 H.zero_singleton negbK in E22009.
 change (Store.acc (22009%num) store=C.fit (Fuint 64) (Store.acc (22012%num) store)) in E22009.
 rewrite (P.fit_at_width _ _ W22012) E22012 in E22009.
 exact E22009.
Qed.
Lemma value_22006 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22006%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22006:=H.node_at view 261 (22006%num) _ Logic.eq_refl.
 have N22009:=H.node_at view 260 (22009%num) _ Logic.eq_refl.
 have T22009:=H.typed64_at view 120 (22009%num) Logic.eq_refl.
 have T22010:=H.typed64_at view 72 (22010%num) Logic.eq_refl.
 have W22009:=@H.node_width choices phase [::] te store (22009%num) _ 64 N22009 T22009.
 have E22011:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22011 view Address.
 have E22009:=value_22009 view Address.
 have [Q22006 E22006]:=P.node_legacy choices phase [::] te store (22006%num) _ N22006 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22006.
 cbn [L.type_of_fexpr] in E22006.
 rewrite T22010 T22009 in E22006.
 rewrite !zext0 E22011 H.zero_singleton negbK in E22006.
 change (Store.acc (22006%num) store=C.fit (Fuint 64) (Store.acc (22009%num) store)) in E22006.
 rewrite (P.fit_at_width _ _ W22009) E22009 in E22006.
 exact E22006.
Qed.
Lemma value_22003 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22003%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22003:=H.node_at view 262 (22003%num) _ Logic.eq_refl.
 have N22006:=H.node_at view 261 (22006%num) _ Logic.eq_refl.
 have T22006:=H.typed64_at view 121 (22006%num) Logic.eq_refl.
 have T22007:=H.typed64_at view 71 (22007%num) Logic.eq_refl.
 have W22006:=@H.node_width choices phase [::] te store (22006%num) _ 64 N22006 T22006.
 have E22008:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22008 view Address.
 have E22006:=value_22006 view Address.
 have [Q22003 E22003]:=P.node_legacy choices phase [::] te store (22003%num) _ N22003 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22003.
 cbn [L.type_of_fexpr] in E22003.
 rewrite T22007 T22006 in E22003.
 rewrite !zext0 E22008 H.zero_singleton negbK in E22003.
 change (Store.acc (22003%num) store=C.fit (Fuint 64) (Store.acc (22006%num) store)) in E22003.
 rewrite (P.fit_at_width _ _ W22006) E22006 in E22003.
 exact E22003.
Qed.
Lemma value_22000 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22000%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22000:=H.node_at view 263 (22000%num) _ Logic.eq_refl.
 have N22003:=H.node_at view 262 (22003%num) _ Logic.eq_refl.
 have T22003:=H.typed64_at view 122 (22003%num) Logic.eq_refl.
 have T22004:=H.typed64_at view 70 (22004%num) Logic.eq_refl.
 have W22003:=@H.node_width choices phase [::] te store (22003%num) _ 64 N22003 T22003.
 have E22005:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22005 view Address.
 have E22003:=value_22003 view Address.
 have [Q22000 E22000]:=P.node_legacy choices phase [::] te store (22000%num) _ N22000 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22000.
 cbn [L.type_of_fexpr] in E22000.
 rewrite T22004 T22003 in E22000.
 rewrite !zext0 E22005 H.zero_singleton negbK in E22000.
 change (Store.acc (22000%num) store=C.fit (Fuint 64) (Store.acc (22003%num) store)) in E22000.
 rewrite (P.fit_at_width _ _ W22003) E22003 in E22000.
 exact E22000.
Qed.
Lemma value_21997 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (21997%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N21997:=H.node_at view 264 (21997%num) _ Logic.eq_refl.
 have N22000:=H.node_at view 263 (22000%num) _ Logic.eq_refl.
 have T22000:=H.typed64_at view 123 (22000%num) Logic.eq_refl.
 have T22001:=H.typed64_at view 69 (22001%num) Logic.eq_refl.
 have W22000:=@H.node_width choices phase [::] te store (22000%num) _ 64 N22000 T22000.
 have E22002:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22002 view Address.
 have E22000:=value_22000 view Address.
 have [Q21997 E21997]:=P.node_legacy choices phase [::] te store (21997%num) _ N21997 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E21997.
 cbn [L.type_of_fexpr] in E21997.
 rewrite T22001 T22000 in E21997.
 rewrite !zext0 E22002 H.zero_singleton negbK in E21997.
 change (Store.acc (21997%num) store=C.fit (Fuint 64) (Store.acc (22000%num) store)) in E21997.
 rewrite (P.fit_at_width _ _ W22000) E22000 in E21997.
 exact E21997.
Qed.
Lemma value_21994 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (21994%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N21994:=H.node_at view 265 (21994%num) _ Logic.eq_refl.
 have N21997:=H.node_at view 264 (21997%num) _ Logic.eq_refl.
 have T21997:=H.typed64_at view 124 (21997%num) Logic.eq_refl.
 have T21998:=H.typed64_at view 68 (21998%num) Logic.eq_refl.
 have W21997:=@H.node_width choices phase [::] te store (21997%num) _ 64 N21997 T21997.
 have E21999:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_21999 view Address.
 have E21997:=value_21997 view Address.
 have [Q21994 E21994]:=P.node_legacy choices phase [::] te store (21994%num) _ N21994 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E21994.
 cbn [L.type_of_fexpr] in E21994.
 rewrite T21998 T21997 in E21994.
 rewrite !zext0 E21999 H.zero_singleton negbK in E21994.
 change (Store.acc (21994%num) store=C.fit (Fuint 64) (Store.acc (21997%num) store)) in E21994.
 rewrite (P.fit_at_width _ _ W21997) E21997 in E21994.
 exact E21994.
Qed.
Lemma value_21991 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (21991%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N21991:=H.node_at view 266 (21991%num) _ Logic.eq_refl.
 have N21994:=H.node_at view 265 (21994%num) _ Logic.eq_refl.
 have T21994:=H.typed64_at view 125 (21994%num) Logic.eq_refl.
 have T21995:=H.typed64_at view 67 (21995%num) Logic.eq_refl.
 have W21994:=@H.node_width choices phase [::] te store (21994%num) _ 64 N21994 T21994.
 have E21996:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_21996 view Address.
 have E21994:=value_21994 view Address.
 have [Q21991 E21991]:=P.node_legacy choices phase [::] te store (21991%num) _ N21991 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E21991.
 cbn [L.type_of_fexpr] in E21991.
 rewrite T21995 T21994 in E21991.
 rewrite !zext0 E21996 H.zero_singleton negbK in E21991.
 change (Store.acc (21991%num) store=C.fit (Fuint 64) (Store.acc (21994%num) store)) in E21991.
 rewrite (P.fit_at_width _ _ W21994) E21994 in E21991.
 exact E21991.
Qed.
Lemma value_21988 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (21988%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N21988:=H.node_at view 267 (21988%num) _ Logic.eq_refl.
 have N21991:=H.node_at view 266 (21991%num) _ Logic.eq_refl.
 have T21991:=H.typed64_at view 126 (21991%num) Logic.eq_refl.
 have T21992:=H.typed64_at view 66 (21992%num) Logic.eq_refl.
 have W21991:=@H.node_width choices phase [::] te store (21991%num) _ 64 N21991 T21991.
 have E21993:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_21993 view Address.
 have E21991:=value_21991 view Address.
 have [Q21988 E21988]:=P.node_legacy choices phase [::] te store (21988%num) _ N21988 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E21988.
 cbn [L.type_of_fexpr] in E21988.
 rewrite T21992 T21991 in E21988.
 rewrite !zext0 E21993 H.zero_singleton negbK in E21988.
 change (Store.acc (21988%num) store=C.fit (Fuint 64) (Store.acc (21991%num) store)) in E21988.
 rewrite (P.fit_at_width _ _ W21991) E21991 in E21988.
 exact E21988.
Qed.
Lemma value_21985 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (21985%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N21985:=H.node_at view 268 (21985%num) _ Logic.eq_refl.
 have N21988:=H.node_at view 267 (21988%num) _ Logic.eq_refl.
 have T21988:=H.typed64_at view 127 (21988%num) Logic.eq_refl.
 have T21989:=H.typed64_at view 65 (21989%num) Logic.eq_refl.
 have W21988:=@H.node_width choices phase [::] te store (21988%num) _ 64 N21988 T21988.
 have E21990:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_21990 view Address.
 have E21988:=value_21988 view Address.
 have [Q21985 E21985]:=P.node_legacy choices phase [::] te store (21985%num) _ N21985 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E21985.
 cbn [L.type_of_fexpr] in E21985.
 rewrite T21989 T21988 in E21985.
 rewrite !zext0 E21990 H.zero_singleton negbK in E21985.
 change (Store.acc (21985%num) store=C.fit (Fuint 64) (Store.acc (21988%num) store)) in E21985.
 rewrite (P.fit_at_width _ _ W21988) E21988 in E21985.
 exact E21985.
Qed.
Lemma value_21972 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (21972%num)(C.current_values(V.view_state view))=
 (ones 64).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N21972:=H.node_at view 269 (21972%num) _ Logic.eq_refl.
 have N21985:=H.node_at view 268 (21985%num) _ Logic.eq_refl.
 have T21985:=H.typed64_at view 128 (21985%num) Logic.eq_refl.
 have T21986:=H.typed64_at view 64 (21986%num) Logic.eq_refl.
 have W21985:=@H.node_width choices phase [::] te store (21985%num) _ 64 N21985 T21985.
 have E21987:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_21987 view Address.
 have E21985:=value_21985 view Address.
 have [Q21972 E21972]:=P.node_legacy choices phase [::] te store (21972%num) _ N21972 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E21972.
 cbn [L.type_of_fexpr] in E21972.
 rewrite T21986 T21985 in E21972.
 rewrite !zext0 E21987 H.zero_singleton negbK in E21972.
 change (Store.acc (21972%num) store=C.fit (Fuint 64) (Store.acc (21985%num) store)) in E21972.
 rewrite (P.fit_at_width _ _ W21985) E21985 in E21972.
 exact E21972.
Qed.
Print Assumptions value_21972.
End ReferenceMisaReadMask64.
