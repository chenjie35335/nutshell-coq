From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceMisaReadHelpers ReferenceMisaReadGuards.
Module ReferenceMisaReadAddressMask.
Module C:=LoCircuit.LoCircuit.
Module L:=LoFirrtl.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module H:=ReferenceMisaReadHelpers.ReferenceMisaReadHelpers.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env Store.acc TE.vtyp.
(* Each actual-node equation is checked in its own small proof context.
   The only semantic premise is the original address769 selection. *)
Lemma value_22215 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22215%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22215:=H.node_at view 56 (22215%num) _ Logic.eq_refl.
 have E22217:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22217 view Address.
 have [Q22215 E22215]:=P.node_legacy choices phase [::] te store (22215%num) _ N22215 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22215.
 cbn [L.type_of_fexpr] in E22215.
 rewrite !zext0 E22217 H.zero_singleton negbK in E22215.
 change (Store.acc (22215%num) store=[::true]) in E22215.
 exact E22215.
Qed.
Lemma value_22213 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22213%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22213:=H.node_at view 57 (22213%num) _ Logic.eq_refl.
 have N22215:=H.node_at view 56 (22215%num) _ Logic.eq_refl.
 have T22215:=H.typed1_at view 30 (22215%num) Logic.eq_refl.
 have W22215:=@H.node_width choices phase [::] te store (22215%num) _ 1 N22215 T22215.
 have E22216:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22216 view Address.
 have E22215:=value_22215 view Address.
 have [Q22213 E22213]:=P.node_legacy choices phase [::] te store (22213%num) _ N22213 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22213.
 cbn [L.type_of_fexpr] in E22213.
 rewrite T22215 in E22213.
 rewrite !zext0 E22216 H.zero_singleton negbK in E22213.
 change (Store.acc (22213%num) store=C.fit (Fuint 1) (Store.acc (22215%num) store)) in E22213.
 rewrite (P.fit_at_width _ _ W22215) E22215 in E22213.
 exact E22213.
Qed.
Lemma value_22211 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22211%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22211:=H.node_at view 58 (22211%num) _ Logic.eq_refl.
 have N22213:=H.node_at view 57 (22213%num) _ Logic.eq_refl.
 have T22213:=H.typed1_at view 31 (22213%num) Logic.eq_refl.
 have W22213:=@H.node_width choices phase [::] te store (22213%num) _ 1 N22213 T22213.
 have E22214:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22214 view Address.
 have E22213:=value_22213 view Address.
 have [Q22211 E22211]:=P.node_legacy choices phase [::] te store (22211%num) _ N22211 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22211.
 cbn [L.type_of_fexpr] in E22211.
 rewrite T22213 in E22211.
 rewrite !zext0 E22214 H.zero_singleton negbK in E22211.
 change (Store.acc (22211%num) store=C.fit (Fuint 1) (Store.acc (22213%num) store)) in E22211.
 rewrite (P.fit_at_width _ _ W22213) E22213 in E22211.
 exact E22211.
Qed.
Lemma value_22209 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22209%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22209:=H.node_at view 59 (22209%num) _ Logic.eq_refl.
 have N22211:=H.node_at view 58 (22211%num) _ Logic.eq_refl.
 have T22211:=H.typed1_at view 32 (22211%num) Logic.eq_refl.
 have W22211:=@H.node_width choices phase [::] te store (22211%num) _ 1 N22211 T22211.
 have E22212:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22212 view Address.
 have E22211:=value_22211 view Address.
 have [Q22209 E22209]:=P.node_legacy choices phase [::] te store (22209%num) _ N22209 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22209.
 cbn [L.type_of_fexpr] in E22209.
 rewrite T22211 in E22209.
 rewrite !zext0 E22212 H.zero_singleton negbK in E22209.
 change (Store.acc (22209%num) store=C.fit (Fuint 1) (Store.acc (22211%num) store)) in E22209.
 rewrite (P.fit_at_width _ _ W22211) E22211 in E22209.
 exact E22209.
Qed.
Lemma value_22207 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22207%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22207:=H.node_at view 60 (22207%num) _ Logic.eq_refl.
 have N22209:=H.node_at view 59 (22209%num) _ Logic.eq_refl.
 have T22209:=H.typed1_at view 33 (22209%num) Logic.eq_refl.
 have W22209:=@H.node_width choices phase [::] te store (22209%num) _ 1 N22209 T22209.
 have E22210:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22210 view Address.
 have E22209:=value_22209 view Address.
 have [Q22207 E22207]:=P.node_legacy choices phase [::] te store (22207%num) _ N22207 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22207.
 cbn [L.type_of_fexpr] in E22207.
 rewrite T22209 in E22207.
 rewrite !zext0 E22210 H.zero_singleton negbK in E22207.
 change (Store.acc (22207%num) store=C.fit (Fuint 1) (Store.acc (22209%num) store)) in E22207.
 rewrite (P.fit_at_width _ _ W22209) E22209 in E22207.
 exact E22207.
Qed.
Lemma value_22205 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22205%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22205:=H.node_at view 61 (22205%num) _ Logic.eq_refl.
 have N22207:=H.node_at view 60 (22207%num) _ Logic.eq_refl.
 have T22207:=H.typed1_at view 34 (22207%num) Logic.eq_refl.
 have W22207:=@H.node_width choices phase [::] te store (22207%num) _ 1 N22207 T22207.
 have E22208:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22208 view Address.
 have E22207:=value_22207 view Address.
 have [Q22205 E22205]:=P.node_legacy choices phase [::] te store (22205%num) _ N22205 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22205.
 cbn [L.type_of_fexpr] in E22205.
 rewrite T22207 in E22205.
 rewrite !zext0 E22208 H.zero_singleton negbK in E22205.
 change (Store.acc (22205%num) store=C.fit (Fuint 1) (Store.acc (22207%num) store)) in E22205.
 rewrite (P.fit_at_width _ _ W22207) E22207 in E22205.
 exact E22205.
Qed.
Lemma value_22203 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22203%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22203:=H.node_at view 62 (22203%num) _ Logic.eq_refl.
 have N22205:=H.node_at view 61 (22205%num) _ Logic.eq_refl.
 have T22205:=H.typed1_at view 35 (22205%num) Logic.eq_refl.
 have W22205:=@H.node_width choices phase [::] te store (22205%num) _ 1 N22205 T22205.
 have E22206:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22206 view Address.
 have E22205:=value_22205 view Address.
 have [Q22203 E22203]:=P.node_legacy choices phase [::] te store (22203%num) _ N22203 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22203.
 cbn [L.type_of_fexpr] in E22203.
 rewrite T22205 in E22203.
 rewrite !zext0 E22206 H.zero_singleton negbK in E22203.
 change (Store.acc (22203%num) store=C.fit (Fuint 1) (Store.acc (22205%num) store)) in E22203.
 rewrite (P.fit_at_width _ _ W22205) E22205 in E22203.
 exact E22203.
Qed.
Lemma value_22201 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22201%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22201:=H.node_at view 63 (22201%num) _ Logic.eq_refl.
 have N22203:=H.node_at view 62 (22203%num) _ Logic.eq_refl.
 have T22203:=H.typed1_at view 36 (22203%num) Logic.eq_refl.
 have W22203:=@H.node_width choices phase [::] te store (22203%num) _ 1 N22203 T22203.
 have E22204:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22204 view Address.
 have E22203:=value_22203 view Address.
 have [Q22201 E22201]:=P.node_legacy choices phase [::] te store (22201%num) _ N22201 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22201.
 cbn [L.type_of_fexpr] in E22201.
 rewrite T22203 in E22201.
 rewrite !zext0 E22204 H.zero_singleton negbK in E22201.
 change (Store.acc (22201%num) store=C.fit (Fuint 1) (Store.acc (22203%num) store)) in E22201.
 rewrite (P.fit_at_width _ _ W22203) E22203 in E22201.
 exact E22201.
Qed.
Lemma value_22199 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22199%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22199:=H.node_at view 64 (22199%num) _ Logic.eq_refl.
 have N22201:=H.node_at view 63 (22201%num) _ Logic.eq_refl.
 have T22201:=H.typed1_at view 37 (22201%num) Logic.eq_refl.
 have W22201:=@H.node_width choices phase [::] te store (22201%num) _ 1 N22201 T22201.
 have E22202:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22202 view Address.
 have E22201:=value_22201 view Address.
 have [Q22199 E22199]:=P.node_legacy choices phase [::] te store (22199%num) _ N22199 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22199.
 cbn [L.type_of_fexpr] in E22199.
 rewrite T22201 in E22199.
 rewrite !zext0 E22202 H.zero_singleton negbK in E22199.
 change (Store.acc (22199%num) store=C.fit (Fuint 1) (Store.acc (22201%num) store)) in E22199.
 rewrite (P.fit_at_width _ _ W22201) E22201 in E22199.
 exact E22199.
Qed.
Lemma value_22197 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22197%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22197:=H.node_at view 65 (22197%num) _ Logic.eq_refl.
 have N22199:=H.node_at view 64 (22199%num) _ Logic.eq_refl.
 have T22199:=H.typed1_at view 38 (22199%num) Logic.eq_refl.
 have W22199:=@H.node_width choices phase [::] te store (22199%num) _ 1 N22199 T22199.
 have E22200:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22200 view Address.
 have E22199:=value_22199 view Address.
 have [Q22197 E22197]:=P.node_legacy choices phase [::] te store (22197%num) _ N22197 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22197.
 cbn [L.type_of_fexpr] in E22197.
 rewrite T22199 in E22197.
 rewrite !zext0 E22200 H.zero_singleton negbK in E22197.
 change (Store.acc (22197%num) store=C.fit (Fuint 1) (Store.acc (22199%num) store)) in E22197.
 rewrite (P.fit_at_width _ _ W22199) E22199 in E22197.
 exact E22197.
Qed.
Lemma value_22195 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22195%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22195:=H.node_at view 66 (22195%num) _ Logic.eq_refl.
 have N22197:=H.node_at view 65 (22197%num) _ Logic.eq_refl.
 have T22197:=H.typed1_at view 39 (22197%num) Logic.eq_refl.
 have W22197:=@H.node_width choices phase [::] te store (22197%num) _ 1 N22197 T22197.
 have E22198:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22198 view Address.
 have E22197:=value_22197 view Address.
 have [Q22195 E22195]:=P.node_legacy choices phase [::] te store (22195%num) _ N22195 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22195.
 cbn [L.type_of_fexpr] in E22195.
 rewrite T22197 in E22195.
 rewrite !zext0 E22198 H.zero_singleton negbK in E22195.
 change (Store.acc (22195%num) store=C.fit (Fuint 1) (Store.acc (22197%num) store)) in E22195.
 rewrite (P.fit_at_width _ _ W22197) E22197 in E22195.
 exact E22195.
Qed.
Lemma value_22193 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22193%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22193:=H.node_at view 67 (22193%num) _ Logic.eq_refl.
 have N22195:=H.node_at view 66 (22195%num) _ Logic.eq_refl.
 have T22195:=H.typed1_at view 40 (22195%num) Logic.eq_refl.
 have W22195:=@H.node_width choices phase [::] te store (22195%num) _ 1 N22195 T22195.
 have E22196:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22196 view Address.
 have E22195:=value_22195 view Address.
 have [Q22193 E22193]:=P.node_legacy choices phase [::] te store (22193%num) _ N22193 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22193.
 cbn [L.type_of_fexpr] in E22193.
 rewrite T22195 in E22193.
 rewrite !zext0 E22196 H.zero_singleton negbK in E22193.
 change (Store.acc (22193%num) store=C.fit (Fuint 1) (Store.acc (22195%num) store)) in E22193.
 rewrite (P.fit_at_width _ _ W22195) E22195 in E22193.
 exact E22193.
Qed.
Lemma value_22191 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22191%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22191:=H.node_at view 68 (22191%num) _ Logic.eq_refl.
 have N22193:=H.node_at view 67 (22193%num) _ Logic.eq_refl.
 have T22193:=H.typed1_at view 41 (22193%num) Logic.eq_refl.
 have W22193:=@H.node_width choices phase [::] te store (22193%num) _ 1 N22193 T22193.
 have E22194:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22194 view Address.
 have E22193:=value_22193 view Address.
 have [Q22191 E22191]:=P.node_legacy choices phase [::] te store (22191%num) _ N22191 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22191.
 cbn [L.type_of_fexpr] in E22191.
 rewrite T22193 in E22191.
 rewrite !zext0 E22194 H.zero_singleton negbK in E22191.
 change (Store.acc (22191%num) store=C.fit (Fuint 1) (Store.acc (22193%num) store)) in E22191.
 rewrite (P.fit_at_width _ _ W22193) E22193 in E22191.
 exact E22191.
Qed.
Lemma value_22189 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22189%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22189:=H.node_at view 69 (22189%num) _ Logic.eq_refl.
 have N22191:=H.node_at view 68 (22191%num) _ Logic.eq_refl.
 have T22191:=H.typed1_at view 42 (22191%num) Logic.eq_refl.
 have W22191:=@H.node_width choices phase [::] te store (22191%num) _ 1 N22191 T22191.
 have E22192:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22192 view Address.
 have E22191:=value_22191 view Address.
 have [Q22189 E22189]:=P.node_legacy choices phase [::] te store (22189%num) _ N22189 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22189.
 cbn [L.type_of_fexpr] in E22189.
 rewrite T22191 in E22189.
 rewrite !zext0 E22192 H.zero_singleton negbK in E22189.
 change (Store.acc (22189%num) store=C.fit (Fuint 1) (Store.acc (22191%num) store)) in E22189.
 rewrite (P.fit_at_width _ _ W22191) E22191 in E22189.
 exact E22189.
Qed.
Lemma value_22187 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22187%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22187:=H.node_at view 70 (22187%num) _ Logic.eq_refl.
 have N22189:=H.node_at view 69 (22189%num) _ Logic.eq_refl.
 have T22189:=H.typed1_at view 43 (22189%num) Logic.eq_refl.
 have W22189:=@H.node_width choices phase [::] te store (22189%num) _ 1 N22189 T22189.
 have E22190:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22190 view Address.
 have E22189:=value_22189 view Address.
 have [Q22187 E22187]:=P.node_legacy choices phase [::] te store (22187%num) _ N22187 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22187.
 cbn [L.type_of_fexpr] in E22187.
 rewrite T22189 in E22187.
 rewrite !zext0 E22190 H.zero_singleton negbK in E22187.
 change (Store.acc (22187%num) store=C.fit (Fuint 1) (Store.acc (22189%num) store)) in E22187.
 rewrite (P.fit_at_width _ _ W22189) E22189 in E22187.
 exact E22187.
Qed.
Lemma value_22185 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22185%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22185:=H.node_at view 71 (22185%num) _ Logic.eq_refl.
 have N22187:=H.node_at view 70 (22187%num) _ Logic.eq_refl.
 have T22187:=H.typed1_at view 44 (22187%num) Logic.eq_refl.
 have W22187:=@H.node_width choices phase [::] te store (22187%num) _ 1 N22187 T22187.
 have E22188:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22188 view Address.
 have E22187:=value_22187 view Address.
 have [Q22185 E22185]:=P.node_legacy choices phase [::] te store (22185%num) _ N22185 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22185.
 cbn [L.type_of_fexpr] in E22185.
 rewrite T22187 in E22185.
 rewrite !zext0 E22188 H.zero_singleton negbK in E22185.
 change (Store.acc (22185%num) store=C.fit (Fuint 1) (Store.acc (22187%num) store)) in E22185.
 rewrite (P.fit_at_width _ _ W22187) E22187 in E22185.
 exact E22185.
Qed.
Lemma value_22183 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22183%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22183:=H.node_at view 72 (22183%num) _ Logic.eq_refl.
 have N22185:=H.node_at view 71 (22185%num) _ Logic.eq_refl.
 have T22185:=H.typed1_at view 45 (22185%num) Logic.eq_refl.
 have W22185:=@H.node_width choices phase [::] te store (22185%num) _ 1 N22185 T22185.
 have E22186:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22186 view Address.
 have E22185:=value_22185 view Address.
 have [Q22183 E22183]:=P.node_legacy choices phase [::] te store (22183%num) _ N22183 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22183.
 cbn [L.type_of_fexpr] in E22183.
 rewrite T22185 in E22183.
 rewrite !zext0 E22186 H.zero_singleton negbK in E22183.
 change (Store.acc (22183%num) store=C.fit (Fuint 1) (Store.acc (22185%num) store)) in E22183.
 rewrite (P.fit_at_width _ _ W22185) E22185 in E22183.
 exact E22183.
Qed.
Lemma value_22181 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22181%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22181:=H.node_at view 73 (22181%num) _ Logic.eq_refl.
 have N22183:=H.node_at view 72 (22183%num) _ Logic.eq_refl.
 have T22183:=H.typed1_at view 46 (22183%num) Logic.eq_refl.
 have W22183:=@H.node_width choices phase [::] te store (22183%num) _ 1 N22183 T22183.
 have E22184:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22184 view Address.
 have E22183:=value_22183 view Address.
 have [Q22181 E22181]:=P.node_legacy choices phase [::] te store (22181%num) _ N22181 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22181.
 cbn [L.type_of_fexpr] in E22181.
 rewrite T22183 in E22181.
 rewrite !zext0 E22184 H.zero_singleton negbK in E22181.
 change (Store.acc (22181%num) store=C.fit (Fuint 1) (Store.acc (22183%num) store)) in E22181.
 rewrite (P.fit_at_width _ _ W22183) E22183 in E22181.
 exact E22181.
Qed.
Lemma value_22179 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22179%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22179:=H.node_at view 74 (22179%num) _ Logic.eq_refl.
 have N22181:=H.node_at view 73 (22181%num) _ Logic.eq_refl.
 have T22181:=H.typed1_at view 47 (22181%num) Logic.eq_refl.
 have W22181:=@H.node_width choices phase [::] te store (22181%num) _ 1 N22181 T22181.
 have E22182:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22182 view Address.
 have E22181:=value_22181 view Address.
 have [Q22179 E22179]:=P.node_legacy choices phase [::] te store (22179%num) _ N22179 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22179.
 cbn [L.type_of_fexpr] in E22179.
 rewrite T22181 in E22179.
 rewrite !zext0 E22182 H.zero_singleton negbK in E22179.
 change (Store.acc (22179%num) store=C.fit (Fuint 1) (Store.acc (22181%num) store)) in E22179.
 rewrite (P.fit_at_width _ _ W22181) E22181 in E22179.
 exact E22179.
Qed.
Lemma value_22177 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22177%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22177:=H.node_at view 75 (22177%num) _ Logic.eq_refl.
 have N22179:=H.node_at view 74 (22179%num) _ Logic.eq_refl.
 have T22179:=H.typed1_at view 48 (22179%num) Logic.eq_refl.
 have W22179:=@H.node_width choices phase [::] te store (22179%num) _ 1 N22179 T22179.
 have E22180:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22180 view Address.
 have E22179:=value_22179 view Address.
 have [Q22177 E22177]:=P.node_legacy choices phase [::] te store (22177%num) _ N22177 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22177.
 cbn [L.type_of_fexpr] in E22177.
 rewrite T22179 in E22177.
 rewrite !zext0 E22180 H.zero_singleton negbK in E22177.
 change (Store.acc (22177%num) store=C.fit (Fuint 1) (Store.acc (22179%num) store)) in E22177.
 rewrite (P.fit_at_width _ _ W22179) E22179 in E22177.
 exact E22177.
Qed.
Lemma value_22175 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22175%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22175:=H.node_at view 76 (22175%num) _ Logic.eq_refl.
 have N22177:=H.node_at view 75 (22177%num) _ Logic.eq_refl.
 have T22177:=H.typed1_at view 49 (22177%num) Logic.eq_refl.
 have W22177:=@H.node_width choices phase [::] te store (22177%num) _ 1 N22177 T22177.
 have E22178:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22178 view Address.
 have E22177:=value_22177 view Address.
 have [Q22175 E22175]:=P.node_legacy choices phase [::] te store (22175%num) _ N22175 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22175.
 cbn [L.type_of_fexpr] in E22175.
 rewrite T22177 in E22175.
 rewrite !zext0 E22178 H.zero_singleton negbK in E22175.
 change (Store.acc (22175%num) store=C.fit (Fuint 1) (Store.acc (22177%num) store)) in E22175.
 rewrite (P.fit_at_width _ _ W22177) E22177 in E22175.
 exact E22175.
Qed.
Lemma value_22173 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22173%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22173:=H.node_at view 77 (22173%num) _ Logic.eq_refl.
 have N22175:=H.node_at view 76 (22175%num) _ Logic.eq_refl.
 have T22175:=H.typed1_at view 50 (22175%num) Logic.eq_refl.
 have W22175:=@H.node_width choices phase [::] te store (22175%num) _ 1 N22175 T22175.
 have E22176:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22176 view Address.
 have E22175:=value_22175 view Address.
 have [Q22173 E22173]:=P.node_legacy choices phase [::] te store (22173%num) _ N22173 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22173.
 cbn [L.type_of_fexpr] in E22173.
 rewrite T22175 in E22173.
 rewrite !zext0 E22176 H.zero_singleton negbK in E22173.
 change (Store.acc (22173%num) store=C.fit (Fuint 1) (Store.acc (22175%num) store)) in E22173.
 rewrite (P.fit_at_width _ _ W22175) E22175 in E22173.
 exact E22173.
Qed.
Lemma value_22171 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22171%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22171:=H.node_at view 78 (22171%num) _ Logic.eq_refl.
 have N22173:=H.node_at view 77 (22173%num) _ Logic.eq_refl.
 have T22173:=H.typed1_at view 51 (22173%num) Logic.eq_refl.
 have W22173:=@H.node_width choices phase [::] te store (22173%num) _ 1 N22173 T22173.
 have E22174:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22174 view Address.
 have E22173:=value_22173 view Address.
 have [Q22171 E22171]:=P.node_legacy choices phase [::] te store (22171%num) _ N22171 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22171.
 cbn [L.type_of_fexpr] in E22171.
 rewrite T22173 in E22171.
 rewrite !zext0 E22174 H.zero_singleton negbK in E22171.
 change (Store.acc (22171%num) store=C.fit (Fuint 1) (Store.acc (22173%num) store)) in E22171.
 rewrite (P.fit_at_width _ _ W22173) E22173 in E22171.
 exact E22171.
Qed.
Lemma value_22169 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22169%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22169:=H.node_at view 79 (22169%num) _ Logic.eq_refl.
 have N22171:=H.node_at view 78 (22171%num) _ Logic.eq_refl.
 have T22171:=H.typed1_at view 52 (22171%num) Logic.eq_refl.
 have W22171:=@H.node_width choices phase [::] te store (22171%num) _ 1 N22171 T22171.
 have E22172:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22172 view Address.
 have E22171:=value_22171 view Address.
 have [Q22169 E22169]:=P.node_legacy choices phase [::] te store (22169%num) _ N22169 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22169.
 cbn [L.type_of_fexpr] in E22169.
 rewrite T22171 in E22169.
 rewrite !zext0 E22172 H.zero_singleton negbK in E22169.
 change (Store.acc (22169%num) store=C.fit (Fuint 1) (Store.acc (22171%num) store)) in E22169.
 rewrite (P.fit_at_width _ _ W22171) E22171 in E22169.
 exact E22169.
Qed.
Lemma value_22167 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22167%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22167:=H.node_at view 80 (22167%num) _ Logic.eq_refl.
 have N22169:=H.node_at view 79 (22169%num) _ Logic.eq_refl.
 have T22169:=H.typed1_at view 53 (22169%num) Logic.eq_refl.
 have W22169:=@H.node_width choices phase [::] te store (22169%num) _ 1 N22169 T22169.
 have E22170:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22170 view Address.
 have E22169:=value_22169 view Address.
 have [Q22167 E22167]:=P.node_legacy choices phase [::] te store (22167%num) _ N22167 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22167.
 cbn [L.type_of_fexpr] in E22167.
 rewrite T22169 in E22167.
 rewrite !zext0 E22170 H.zero_singleton negbK in E22167.
 change (Store.acc (22167%num) store=C.fit (Fuint 1) (Store.acc (22169%num) store)) in E22167.
 rewrite (P.fit_at_width _ _ W22169) E22169 in E22167.
 exact E22167.
Qed.
Lemma value_22165 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22165%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22165:=H.node_at view 81 (22165%num) _ Logic.eq_refl.
 have N22167:=H.node_at view 80 (22167%num) _ Logic.eq_refl.
 have T22167:=H.typed1_at view 54 (22167%num) Logic.eq_refl.
 have W22167:=@H.node_width choices phase [::] te store (22167%num) _ 1 N22167 T22167.
 have E22168:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22168 view Address.
 have E22167:=value_22167 view Address.
 have [Q22165 E22165]:=P.node_legacy choices phase [::] te store (22165%num) _ N22165 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22165.
 cbn [L.type_of_fexpr] in E22165.
 rewrite T22167 in E22165.
 rewrite !zext0 E22168 H.zero_singleton negbK in E22165.
 change (Store.acc (22165%num) store=C.fit (Fuint 1) (Store.acc (22167%num) store)) in E22165.
 rewrite (P.fit_at_width _ _ W22167) E22167 in E22165.
 exact E22165.
Qed.
Lemma value_22163 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22163%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22163:=H.node_at view 82 (22163%num) _ Logic.eq_refl.
 have N22165:=H.node_at view 81 (22165%num) _ Logic.eq_refl.
 have T22165:=H.typed1_at view 55 (22165%num) Logic.eq_refl.
 have W22165:=@H.node_width choices phase [::] te store (22165%num) _ 1 N22165 T22165.
 have E22166:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22166 view Address.
 have E22165:=value_22165 view Address.
 have [Q22163 E22163]:=P.node_legacy choices phase [::] te store (22163%num) _ N22163 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22163.
 cbn [L.type_of_fexpr] in E22163.
 rewrite T22165 in E22163.
 rewrite !zext0 E22166 H.zero_singleton negbK in E22163.
 change (Store.acc (22163%num) store=C.fit (Fuint 1) (Store.acc (22165%num) store)) in E22163.
 rewrite (P.fit_at_width _ _ W22165) E22165 in E22163.
 exact E22163.
Qed.
Lemma value_22161 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22161%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22161:=H.node_at view 83 (22161%num) _ Logic.eq_refl.
 have N22163:=H.node_at view 82 (22163%num) _ Logic.eq_refl.
 have T22163:=H.typed1_at view 56 (22163%num) Logic.eq_refl.
 have W22163:=@H.node_width choices phase [::] te store (22163%num) _ 1 N22163 T22163.
 have E22164:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22164 view Address.
 have E22163:=value_22163 view Address.
 have [Q22161 E22161]:=P.node_legacy choices phase [::] te store (22161%num) _ N22161 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22161.
 cbn [L.type_of_fexpr] in E22161.
 rewrite T22163 in E22161.
 rewrite !zext0 E22164 H.zero_singleton negbK in E22161.
 change (Store.acc (22161%num) store=C.fit (Fuint 1) (Store.acc (22163%num) store)) in E22161.
 rewrite (P.fit_at_width _ _ W22163) E22163 in E22161.
 exact E22161.
Qed.
Lemma value_22159 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22159%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22159:=H.node_at view 84 (22159%num) _ Logic.eq_refl.
 have N22161:=H.node_at view 83 (22161%num) _ Logic.eq_refl.
 have T22161:=H.typed1_at view 57 (22161%num) Logic.eq_refl.
 have W22161:=@H.node_width choices phase [::] te store (22161%num) _ 1 N22161 T22161.
 have E22162:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22162 view Address.
 have E22161:=value_22161 view Address.
 have [Q22159 E22159]:=P.node_legacy choices phase [::] te store (22159%num) _ N22159 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22159.
 cbn [L.type_of_fexpr] in E22159.
 rewrite T22161 in E22159.
 rewrite !zext0 E22162 H.zero_singleton negbK in E22159.
 change (Store.acc (22159%num) store=C.fit (Fuint 1) (Store.acc (22161%num) store)) in E22159.
 rewrite (P.fit_at_width _ _ W22161) E22161 in E22159.
 exact E22159.
Qed.
Lemma value_22157 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22157%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22157:=H.node_at view 85 (22157%num) _ Logic.eq_refl.
 have N22159:=H.node_at view 84 (22159%num) _ Logic.eq_refl.
 have T22159:=H.typed1_at view 58 (22159%num) Logic.eq_refl.
 have W22159:=@H.node_width choices phase [::] te store (22159%num) _ 1 N22159 T22159.
 have E22160:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22160 view Address.
 have E22159:=value_22159 view Address.
 have [Q22157 E22157]:=P.node_legacy choices phase [::] te store (22157%num) _ N22157 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22157.
 cbn [L.type_of_fexpr] in E22157.
 rewrite T22159 in E22157.
 rewrite !zext0 E22160 H.zero_singleton negbK in E22157.
 change (Store.acc (22157%num) store=C.fit (Fuint 1) (Store.acc (22159%num) store)) in E22157.
 rewrite (P.fit_at_width _ _ W22159) E22159 in E22157.
 exact E22157.
Qed.
Lemma value_22155 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22155%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22155:=H.node_at view 86 (22155%num) _ Logic.eq_refl.
 have N22157:=H.node_at view 85 (22157%num) _ Logic.eq_refl.
 have T22157:=H.typed1_at view 59 (22157%num) Logic.eq_refl.
 have W22157:=@H.node_width choices phase [::] te store (22157%num) _ 1 N22157 T22157.
 have E22158:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22158 view Address.
 have E22157:=value_22157 view Address.
 have [Q22155 E22155]:=P.node_legacy choices phase [::] te store (22155%num) _ N22155 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22155.
 cbn [L.type_of_fexpr] in E22155.
 rewrite T22157 in E22155.
 rewrite !zext0 E22158 H.zero_singleton negbK in E22155.
 change (Store.acc (22155%num) store=C.fit (Fuint 1) (Store.acc (22157%num) store)) in E22155.
 rewrite (P.fit_at_width _ _ W22157) E22157 in E22155.
 exact E22155.
Qed.
Lemma value_22153 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22153%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22153:=H.node_at view 87 (22153%num) _ Logic.eq_refl.
 have N22155:=H.node_at view 86 (22155%num) _ Logic.eq_refl.
 have T22155:=H.typed1_at view 60 (22155%num) Logic.eq_refl.
 have W22155:=@H.node_width choices phase [::] te store (22155%num) _ 1 N22155 T22155.
 have E22156:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22156 view Address.
 have E22155:=value_22155 view Address.
 have [Q22153 E22153]:=P.node_legacy choices phase [::] te store (22153%num) _ N22153 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22153.
 cbn [L.type_of_fexpr] in E22153.
 rewrite T22155 in E22153.
 rewrite !zext0 E22156 H.zero_singleton negbK in E22153.
 change (Store.acc (22153%num) store=C.fit (Fuint 1) (Store.acc (22155%num) store)) in E22153.
 rewrite (P.fit_at_width _ _ W22155) E22155 in E22153.
 exact E22153.
Qed.
Lemma value_22151 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22151%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22151:=H.node_at view 88 (22151%num) _ Logic.eq_refl.
 have N22153:=H.node_at view 87 (22153%num) _ Logic.eq_refl.
 have T22153:=H.typed1_at view 61 (22153%num) Logic.eq_refl.
 have W22153:=@H.node_width choices phase [::] te store (22153%num) _ 1 N22153 T22153.
 have E22154:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22154 view Address.
 have E22153:=value_22153 view Address.
 have [Q22151 E22151]:=P.node_legacy choices phase [::] te store (22151%num) _ N22151 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22151.
 cbn [L.type_of_fexpr] in E22151.
 rewrite T22153 in E22151.
 rewrite !zext0 E22154 H.zero_singleton negbK in E22151.
 change (Store.acc (22151%num) store=C.fit (Fuint 1) (Store.acc (22153%num) store)) in E22151.
 rewrite (P.fit_at_width _ _ W22153) E22153 in E22151.
 exact E22151.
Qed.
Lemma value_21971 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (21971%num)(C.current_values(V.view_state view))=
 [::true].
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N21971:=H.node_at view 89 (21971%num) _ Logic.eq_refl.
 have N22151:=H.node_at view 88 (22151%num) _ Logic.eq_refl.
 have T22151:=H.typed1_at view 62 (22151%num) Logic.eq_refl.
 have W22151:=@H.node_width choices phase [::] te store (22151%num) _ 1 N22151 T22151.
 have E22152:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22152 view Address.
 have E22151:=value_22151 view Address.
 have [Q21971 E21971]:=P.node_legacy choices phase [::] te store (21971%num) _ N21971 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E21971.
 cbn [L.type_of_fexpr] in E21971.
 rewrite T22151 in E21971.
 rewrite !zext0 E22152 H.zero_singleton negbK in E21971.
 change (Store.acc (21971%num) store=C.fit (Fuint 1) (Store.acc (22151%num) store)) in E21971.
 rewrite (P.fit_at_width _ _ W22151) E22151 in E21971.
 exact E21971.
Qed.
Print Assumptions value_21971.
End ReferenceMisaReadAddressMask.
