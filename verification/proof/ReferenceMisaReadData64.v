From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceMisaReadHelpers ReferenceMisaReadGuards.
Module ReferenceMisaReadData64.
Module C:=LoCircuit.LoCircuit.
Module L:=LoFirrtl.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module H:=ReferenceMisaReadHelpers.ReferenceMisaReadHelpers.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env Store.acc TE.vtyp.
(* Each actual-node equation is checked in its own small proof context.
   The only semantic premise is the original address769 selection. *)
Lemma value_22148 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22148%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N14662:=H.node_at view 2 (14662%num) _ Logic.eq_refl.
 have N22148:=H.node_at view 141 (22148%num) _ Logic.eq_refl.
 have T14662:=H.typed64_at view 2 (14662%num) Logic.eq_refl.
 have W14662:=@H.node_width choices phase [::] te store (14662%num) _ 64 N14662 T14662.
 have E22150:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22150 view Address.
 have [Q22148 E22148]:=P.node_legacy choices phase [::] te store (22148%num) _ N22148 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22148.
 cbn [L.type_of_fexpr] in E22148.
 rewrite T14662 in E22148.
 rewrite !zext0 E22150 H.zero_singleton negbK in E22148.
 change (Store.acc (22148%num) store=C.fit (Fuint 64) (Store.acc (14662%num) store)) in E22148.
 rewrite (P.fit_at_width _ _ W14662) in E22148.
 exact E22148.
Qed.
Lemma value_22146 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22146%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22146:=H.node_at view 142 (22146%num) _ Logic.eq_refl.
 have N22148:=H.node_at view 141 (22148%num) _ Logic.eq_refl.
 have T14579:=H.typed64_at view 29 (14579%num) Logic.eq_refl.
 have T22148:=H.typed64_at view 30 (22148%num) Logic.eq_refl.
 have W22148:=@H.node_width choices phase [::] te store (22148%num) _ 64 N22148 T22148.
 have E22149:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22149 view Address.
 have E22148:=value_22148 view Address.
 have [Q22146 E22146]:=P.node_legacy choices phase [::] te store (22146%num) _ N22146 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22146.
 cbn [L.type_of_fexpr] in E22146.
 rewrite T14579 T22148 in E22146.
 rewrite !zext0 E22149 H.zero_singleton negbK in E22146.
 change (Store.acc (22146%num) store=C.fit (Fuint 64) (Store.acc (22148%num) store)) in E22146.
 rewrite (P.fit_at_width _ _ W22148) E22148 in E22146.
 exact E22146.
Qed.
Lemma value_22144 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22144%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22144:=H.node_at view 143 (22144%num) _ Logic.eq_refl.
 have N22146:=H.node_at view 142 (22146%num) _ Logic.eq_refl.
 have T14578:=H.typed64_at view 28 (14578%num) Logic.eq_refl.
 have T22146:=H.typed64_at view 31 (22146%num) Logic.eq_refl.
 have W22146:=@H.node_width choices phase [::] te store (22146%num) _ 64 N22146 T22146.
 have E22147:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22147 view Address.
 have E22146:=value_22146 view Address.
 have [Q22144 E22144]:=P.node_legacy choices phase [::] te store (22144%num) _ N22144 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22144.
 cbn [L.type_of_fexpr] in E22144.
 rewrite T14578 T22146 in E22144.
 rewrite !zext0 E22147 H.zero_singleton negbK in E22144.
 change (Store.acc (22144%num) store=C.fit (Fuint 64) (Store.acc (22146%num) store)) in E22144.
 rewrite (P.fit_at_width _ _ W22146) E22146 in E22144.
 exact E22144.
Qed.
Lemma value_22142 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22142%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22142:=H.node_at view 144 (22142%num) _ Logic.eq_refl.
 have N22144:=H.node_at view 143 (22144%num) _ Logic.eq_refl.
 have T14577:=H.typed64_at view 27 (14577%num) Logic.eq_refl.
 have T22144:=H.typed64_at view 32 (22144%num) Logic.eq_refl.
 have W22144:=@H.node_width choices phase [::] te store (22144%num) _ 64 N22144 T22144.
 have E22145:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22145 view Address.
 have E22144:=value_22144 view Address.
 have [Q22142 E22142]:=P.node_legacy choices phase [::] te store (22142%num) _ N22142 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22142.
 cbn [L.type_of_fexpr] in E22142.
 rewrite T14577 T22144 in E22142.
 rewrite !zext0 E22145 H.zero_singleton negbK in E22142.
 change (Store.acc (22142%num) store=C.fit (Fuint 64) (Store.acc (22144%num) store)) in E22142.
 rewrite (P.fit_at_width _ _ W22144) E22144 in E22142.
 exact E22142.
Qed.
Lemma value_22140 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22140%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22140:=H.node_at view 145 (22140%num) _ Logic.eq_refl.
 have N22142:=H.node_at view 144 (22142%num) _ Logic.eq_refl.
 have T14576:=H.typed64_at view 26 (14576%num) Logic.eq_refl.
 have T22142:=H.typed64_at view 33 (22142%num) Logic.eq_refl.
 have W22142:=@H.node_width choices phase [::] te store (22142%num) _ 64 N22142 T22142.
 have E22143:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22143 view Address.
 have E22142:=value_22142 view Address.
 have [Q22140 E22140]:=P.node_legacy choices phase [::] te store (22140%num) _ N22140 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22140.
 cbn [L.type_of_fexpr] in E22140.
 rewrite T14576 T22142 in E22140.
 rewrite !zext0 E22143 H.zero_singleton negbK in E22140.
 change (Store.acc (22140%num) store=C.fit (Fuint 64) (Store.acc (22142%num) store)) in E22140.
 rewrite (P.fit_at_width _ _ W22142) E22142 in E22140.
 exact E22140.
Qed.
Lemma value_22138 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22138%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22138:=H.node_at view 146 (22138%num) _ Logic.eq_refl.
 have N22140:=H.node_at view 145 (22140%num) _ Logic.eq_refl.
 have T14665:=H.typed64_at view 1 (14665%num) Logic.eq_refl.
 have T22140:=H.typed64_at view 34 (22140%num) Logic.eq_refl.
 have W22140:=@H.node_width choices phase [::] te store (22140%num) _ 64 N22140 T22140.
 have E22141:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22141 view Address.
 have E22140:=value_22140 view Address.
 have [Q22138 E22138]:=P.node_legacy choices phase [::] te store (22138%num) _ N22138 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22138.
 cbn [L.type_of_fexpr] in E22138.
 rewrite T14665 T22140 in E22138.
 rewrite !zext0 E22141 H.zero_singleton negbK in E22138.
 change (Store.acc (22138%num) store=C.fit (Fuint 64) (Store.acc (22140%num) store)) in E22138.
 rewrite (P.fit_at_width _ _ W22140) E22140 in E22138.
 exact E22138.
Qed.
Lemma value_22136 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22136%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22136:=H.node_at view 147 (22136%num) _ Logic.eq_refl.
 have N22138:=H.node_at view 146 (22138%num) _ Logic.eq_refl.
 have T14660:=H.typed64_at view 176 (14660%num) Logic.eq_refl.
 have T22138:=H.typed64_at view 35 (22138%num) Logic.eq_refl.
 have W22138:=@H.node_width choices phase [::] te store (22138%num) _ 64 N22138 T22138.
 have E22139:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22139 view Address.
 have E22138:=value_22138 view Address.
 have [Q22136 E22136]:=P.node_legacy choices phase [::] te store (22136%num) _ N22136 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22136.
 cbn [L.type_of_fexpr] in E22136.
 rewrite T14660 T22138 in E22136.
 rewrite !zext0 E22139 H.zero_singleton negbK in E22136.
 change (Store.acc (22136%num) store=C.fit (Fuint 64) (Store.acc (22138%num) store)) in E22136.
 rewrite (P.fit_at_width _ _ W22138) E22138 in E22136.
 exact E22136.
Qed.
Lemma value_22134 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22134%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22134:=H.node_at view 148 (22134%num) _ Logic.eq_refl.
 have N22136:=H.node_at view 147 (22136%num) _ Logic.eq_refl.
 have T14658:=H.typed64_at view 25 (14658%num) Logic.eq_refl.
 have T22136:=H.typed64_at view 36 (22136%num) Logic.eq_refl.
 have W22136:=@H.node_width choices phase [::] te store (22136%num) _ 64 N22136 T22136.
 have E22137:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22137 view Address.
 have E22136:=value_22136 view Address.
 have [Q22134 E22134]:=P.node_legacy choices phase [::] te store (22134%num) _ N22134 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22134.
 cbn [L.type_of_fexpr] in E22134.
 rewrite T14658 T22136 in E22134.
 rewrite !zext0 E22137 H.zero_singleton negbK in E22134.
 change (Store.acc (22134%num) store=C.fit (Fuint 64) (Store.acc (22136%num) store)) in E22134.
 rewrite (P.fit_at_width _ _ W22136) E22136 in E22134.
 exact E22134.
Qed.
Lemma value_22132 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22132%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22132:=H.node_at view 149 (22132%num) _ Logic.eq_refl.
 have N22134:=H.node_at view 148 (22134%num) _ Logic.eq_refl.
 have T14656:=H.typed64_at view 24 (14656%num) Logic.eq_refl.
 have T22134:=H.typed64_at view 37 (22134%num) Logic.eq_refl.
 have W22134:=@H.node_width choices phase [::] te store (22134%num) _ 64 N22134 T22134.
 have E22135:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22135 view Address.
 have E22134:=value_22134 view Address.
 have [Q22132 E22132]:=P.node_legacy choices phase [::] te store (22132%num) _ N22132 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22132.
 cbn [L.type_of_fexpr] in E22132.
 rewrite T14656 T22134 in E22132.
 rewrite !zext0 E22135 H.zero_singleton negbK in E22132.
 change (Store.acc (22132%num) store=C.fit (Fuint 64) (Store.acc (22134%num) store)) in E22132.
 rewrite (P.fit_at_width _ _ W22134) E22134 in E22132.
 exact E22132.
Qed.
Lemma value_22130 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22130%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22130:=H.node_at view 150 (22130%num) _ Logic.eq_refl.
 have N22132:=H.node_at view 149 (22132%num) _ Logic.eq_refl.
 have T14654:=H.typed64_at view 16 (14654%num) Logic.eq_refl.
 have T22132:=H.typed64_at view 38 (22132%num) Logic.eq_refl.
 have W22132:=@H.node_width choices phase [::] te store (22132%num) _ 64 N22132 T22132.
 have E22133:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22133 view Address.
 have E22132:=value_22132 view Address.
 have [Q22130 E22130]:=P.node_legacy choices phase [::] te store (22130%num) _ N22130 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22130.
 cbn [L.type_of_fexpr] in E22130.
 rewrite T14654 T22132 in E22130.
 rewrite !zext0 E22133 H.zero_singleton negbK in E22130.
 change (Store.acc (22130%num) store=C.fit (Fuint 64) (Store.acc (22132%num) store)) in E22130.
 rewrite (P.fit_at_width _ _ W22132) E22132 in E22130.
 exact E22130.
Qed.
Lemma value_22128 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22128%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22128:=H.node_at view 151 (22128%num) _ Logic.eq_refl.
 have N22130:=H.node_at view 150 (22130%num) _ Logic.eq_refl.
 have T14652:=H.typed64_at view 17 (14652%num) Logic.eq_refl.
 have T22130:=H.typed64_at view 39 (22130%num) Logic.eq_refl.
 have W22130:=@H.node_width choices phase [::] te store (22130%num) _ 64 N22130 T22130.
 have E22131:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22131 view Address.
 have E22130:=value_22130 view Address.
 have [Q22128 E22128]:=P.node_legacy choices phase [::] te store (22128%num) _ N22128 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22128.
 cbn [L.type_of_fexpr] in E22128.
 rewrite T14652 T22130 in E22128.
 rewrite !zext0 E22131 H.zero_singleton negbK in E22128.
 change (Store.acc (22128%num) store=C.fit (Fuint 64) (Store.acc (22130%num) store)) in E22128.
 rewrite (P.fit_at_width _ _ W22130) E22130 in E22128.
 exact E22128.
Qed.
Lemma value_22126 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22126%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22126:=H.node_at view 152 (22126%num) _ Logic.eq_refl.
 have N22128:=H.node_at view 151 (22128%num) _ Logic.eq_refl.
 have T15952:=H.typed64_at view 6 (15952%num) Logic.eq_refl.
 have T22128:=H.typed64_at view 40 (22128%num) Logic.eq_refl.
 have W22128:=@H.node_width choices phase [::] te store (22128%num) _ 64 N22128 T22128.
 have E22129:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22129 view Address.
 have E22128:=value_22128 view Address.
 have [Q22126 E22126]:=P.node_legacy choices phase [::] te store (22126%num) _ N22126 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22126.
 cbn [L.type_of_fexpr] in E22126.
 rewrite T15952 T22128 in E22126.
 rewrite !zext0 E22129 H.zero_singleton negbK in E22126.
 change (Store.acc (22126%num) store=C.fit (Fuint 64) (Store.acc (22128%num) store)) in E22126.
 rewrite (P.fit_at_width _ _ W22128) E22128 in E22126.
 exact E22126.
Qed.
Lemma value_22124 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22124%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22124:=H.node_at view 153 (22124%num) _ Logic.eq_refl.
 have N22126:=H.node_at view 152 (22126%num) _ Logic.eq_refl.
 have T14882:=H.typed64_at view 23 (14882%num) Logic.eq_refl.
 have T22126:=H.typed64_at view 41 (22126%num) Logic.eq_refl.
 have W22126:=@H.node_width choices phase [::] te store (22126%num) _ 64 N22126 T22126.
 have E22127:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22127 view Address.
 have E22126:=value_22126 view Address.
 have [Q22124 E22124]:=P.node_legacy choices phase [::] te store (22124%num) _ N22124 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22124.
 cbn [L.type_of_fexpr] in E22124.
 rewrite T14882 T22126 in E22124.
 rewrite !zext0 E22127 H.zero_singleton negbK in E22124.
 change (Store.acc (22124%num) store=C.fit (Fuint 64) (Store.acc (22126%num) store)) in E22124.
 rewrite (P.fit_at_width _ _ W22126) E22126 in E22124.
 exact E22124.
Qed.
Lemma value_22122 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22122%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22122:=H.node_at view 154 (22122%num) _ Logic.eq_refl.
 have N22124:=H.node_at view 153 (22124%num) _ Logic.eq_refl.
 have T14716:=H.typed64_at view 3 (14716%num) Logic.eq_refl.
 have T22124:=H.typed64_at view 42 (22124%num) Logic.eq_refl.
 have W22124:=@H.node_width choices phase [::] te store (22124%num) _ 64 N22124 T22124.
 have E22125:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22125 view Address.
 have E22124:=value_22124 view Address.
 have [Q22122 E22122]:=P.node_legacy choices phase [::] te store (22122%num) _ N22122 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22122.
 cbn [L.type_of_fexpr] in E22122.
 rewrite T14716 T22124 in E22122.
 rewrite !zext0 E22125 H.zero_singleton negbK in E22122.
 change (Store.acc (22122%num) store=C.fit (Fuint 64) (Store.acc (22124%num) store)) in E22122.
 rewrite (P.fit_at_width _ _ W22124) E22124 in E22122.
 exact E22122.
Qed.
Lemma value_22120 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22120%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22120:=H.node_at view 155 (22120%num) _ Logic.eq_refl.
 have N22122:=H.node_at view 154 (22122%num) _ Logic.eq_refl.
 have T14650:=H.typed64_at view 4 (14650%num) Logic.eq_refl.
 have T22122:=H.typed64_at view 43 (22122%num) Logic.eq_refl.
 have W22122:=@H.node_width choices phase [::] te store (22122%num) _ 64 N22122 T22122.
 have E22123:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22123 view Address.
 have E22122:=value_22122 view Address.
 have [Q22120 E22120]:=P.node_legacy choices phase [::] te store (22120%num) _ N22120 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22120.
 cbn [L.type_of_fexpr] in E22120.
 rewrite T14650 T22122 in E22120.
 rewrite !zext0 E22123 H.zero_singleton negbK in E22120.
 change (Store.acc (22120%num) store=C.fit (Fuint 64) (Store.acc (22122%num) store)) in E22120.
 rewrite (P.fit_at_width _ _ W22122) E22122 in E22120.
 exact E22120.
Qed.
Lemma value_22118 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22118%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22118:=H.node_at view 156 (22118%num) _ Logic.eq_refl.
 have N22120:=H.node_at view 155 (22120%num) _ Logic.eq_refl.
 have T14648:=H.typed64_at view 22 (14648%num) Logic.eq_refl.
 have T22120:=H.typed64_at view 44 (22120%num) Logic.eq_refl.
 have W22120:=@H.node_width choices phase [::] te store (22120%num) _ 64 N22120 T22120.
 have E22121:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22121 view Address.
 have E22120:=value_22120 view Address.
 have [Q22118 E22118]:=P.node_legacy choices phase [::] te store (22118%num) _ N22118 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22118.
 cbn [L.type_of_fexpr] in E22118.
 rewrite T14648 T22120 in E22118.
 rewrite !zext0 E22121 H.zero_singleton negbK in E22118.
 change (Store.acc (22118%num) store=C.fit (Fuint 64) (Store.acc (22120%num) store)) in E22118.
 rewrite (P.fit_at_width _ _ W22120) E22120 in E22118.
 exact E22118.
Qed.
Lemma value_22116 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22116%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22116:=H.node_at view 157 (22116%num) _ Logic.eq_refl.
 have N22118:=H.node_at view 156 (22118%num) _ Logic.eq_refl.
 have T14646:=H.typed64_at view 21 (14646%num) Logic.eq_refl.
 have T22118:=H.typed64_at view 45 (22118%num) Logic.eq_refl.
 have W22118:=@H.node_width choices phase [::] te store (22118%num) _ 64 N22118 T22118.
 have E22119:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22119 view Address.
 have E22118:=value_22118 view Address.
 have [Q22116 E22116]:=P.node_legacy choices phase [::] te store (22116%num) _ N22116 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22116.
 cbn [L.type_of_fexpr] in E22116.
 rewrite T14646 T22118 in E22116.
 rewrite !zext0 E22119 H.zero_singleton negbK in E22116.
 change (Store.acc (22116%num) store=C.fit (Fuint 64) (Store.acc (22118%num) store)) in E22116.
 rewrite (P.fit_at_width _ _ W22118) E22118 in E22116.
 exact E22116.
Qed.
Lemma value_22114 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22114%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22114:=H.node_at view 158 (22114%num) _ Logic.eq_refl.
 have N22116:=H.node_at view 157 (22116%num) _ Logic.eq_refl.
 have T14888:=H.typed64_at view 20 (14888%num) Logic.eq_refl.
 have T22116:=H.typed64_at view 46 (22116%num) Logic.eq_refl.
 have W22116:=@H.node_width choices phase [::] te store (22116%num) _ 64 N22116 T22116.
 have E22117:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22117 view Address.
 have E22116:=value_22116 view Address.
 have [Q22114 E22114]:=P.node_legacy choices phase [::] te store (22114%num) _ N22114 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22114.
 cbn [L.type_of_fexpr] in E22114.
 rewrite T14888 T22116 in E22114.
 rewrite !zext0 E22117 H.zero_singleton negbK in E22114.
 change (Store.acc (22114%num) store=C.fit (Fuint 64) (Store.acc (22116%num) store)) in E22114.
 rewrite (P.fit_at_width _ _ W22116) E22116 in E22114.
 exact E22114.
Qed.
Lemma value_22112 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22112%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22112:=H.node_at view 159 (22112%num) _ Logic.eq_refl.
 have N22114:=H.node_at view 158 (22114%num) _ Logic.eq_refl.
 have T14644:=H.typed64_at view 19 (14644%num) Logic.eq_refl.
 have T22114:=H.typed64_at view 47 (22114%num) Logic.eq_refl.
 have W22114:=@H.node_width choices phase [::] te store (22114%num) _ 64 N22114 T22114.
 have E22115:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22115 view Address.
 have E22114:=value_22114 view Address.
 have [Q22112 E22112]:=P.node_legacy choices phase [::] te store (22112%num) _ N22112 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22112.
 cbn [L.type_of_fexpr] in E22112.
 rewrite T14644 T22114 in E22112.
 rewrite !zext0 E22115 H.zero_singleton negbK in E22112.
 change (Store.acc (22112%num) store=C.fit (Fuint 64) (Store.acc (22114%num) store)) in E22112.
 rewrite (P.fit_at_width _ _ W22114) E22114 in E22112.
 exact E22112.
Qed.
Lemma value_22110 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22110%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22110:=H.node_at view 160 (22110%num) _ Logic.eq_refl.
 have N22112:=H.node_at view 159 (22112%num) _ Logic.eq_refl.
 have T16097:=H.typed64_at view 5 (16097%num) Logic.eq_refl.
 have T22112:=H.typed64_at view 48 (22112%num) Logic.eq_refl.
 have W22112:=@H.node_width choices phase [::] te store (22112%num) _ 64 N22112 T22112.
 have E22113:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22113 view Address.
 have E22112:=value_22112 view Address.
 have [Q22110 E22110]:=P.node_legacy choices phase [::] te store (22110%num) _ N22110 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22110.
 cbn [L.type_of_fexpr] in E22110.
 rewrite T16097 T22112 in E22110.
 rewrite !zext0 E22113 H.zero_singleton negbK in E22110.
 change (Store.acc (22110%num) store=C.fit (Fuint 64) (Store.acc (22112%num) store)) in E22110.
 rewrite (P.fit_at_width _ _ W22112) E22112 in E22110.
 exact E22110.
Qed.
Lemma value_22108 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22108%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22108:=H.node_at view 161 (22108%num) _ Logic.eq_refl.
 have N22110:=H.node_at view 160 (22110%num) _ Logic.eq_refl.
 have T14642:=H.typed64_at view 18 (14642%num) Logic.eq_refl.
 have T22110:=H.typed64_at view 49 (22110%num) Logic.eq_refl.
 have W22110:=@H.node_width choices phase [::] te store (22110%num) _ 64 N22110 T22110.
 have E22111:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22111 view Address.
 have E22110:=value_22110 view Address.
 have [Q22108 E22108]:=P.node_legacy choices phase [::] te store (22108%num) _ N22108 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22108.
 cbn [L.type_of_fexpr] in E22108.
 rewrite T14642 T22110 in E22108.
 rewrite !zext0 E22111 H.zero_singleton negbK in E22108.
 change (Store.acc (22108%num) store=C.fit (Fuint 64) (Store.acc (22110%num) store)) in E22108.
 rewrite (P.fit_at_width _ _ W22110) E22110 in E22108.
 exact E22108.
Qed.
Lemma value_22106 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22106%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22106:=H.node_at view 162 (22106%num) _ Logic.eq_refl.
 have N22108:=H.node_at view 161 (22108%num) _ Logic.eq_refl.
 have T14665:=H.typed64_at view 1 (14665%num) Logic.eq_refl.
 have T22108:=H.typed64_at view 50 (22108%num) Logic.eq_refl.
 have W22108:=@H.node_width choices phase [::] te store (22108%num) _ 64 N22108 T22108.
 have E22109:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22109 view Address.
 have E22108:=value_22108 view Address.
 have [Q22106 E22106]:=P.node_legacy choices phase [::] te store (22106%num) _ N22106 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22106.
 cbn [L.type_of_fexpr] in E22106.
 rewrite T14665 T22108 in E22106.
 rewrite !zext0 E22109 H.zero_singleton negbK in E22106.
 change (Store.acc (22106%num) store=C.fit (Fuint 64) (Store.acc (22108%num) store)) in E22106.
 rewrite (P.fit_at_width _ _ W22108) E22108 in E22106.
 exact E22106.
Qed.
Lemma value_22104 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22104%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22104:=H.node_at view 163 (22104%num) _ Logic.eq_refl.
 have N22106:=H.node_at view 162 (22106%num) _ Logic.eq_refl.
 have T14652:=H.typed64_at view 17 (14652%num) Logic.eq_refl.
 have T22106:=H.typed64_at view 51 (22106%num) Logic.eq_refl.
 have W22106:=@H.node_width choices phase [::] te store (22106%num) _ 64 N22106 T22106.
 have E22107:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22107 view Address.
 have E22106:=value_22106 view Address.
 have [Q22104 E22104]:=P.node_legacy choices phase [::] te store (22104%num) _ N22104 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22104.
 cbn [L.type_of_fexpr] in E22104.
 rewrite T14652 T22106 in E22104.
 rewrite !zext0 E22107 H.zero_singleton negbK in E22104.
 change (Store.acc (22104%num) store=C.fit (Fuint 64) (Store.acc (22106%num) store)) in E22104.
 rewrite (P.fit_at_width _ _ W22106) E22106 in E22104.
 exact E22104.
Qed.
Lemma value_22102 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22102%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22102:=H.node_at view 164 (22102%num) _ Logic.eq_refl.
 have N22104:=H.node_at view 163 (22104%num) _ Logic.eq_refl.
 have T14654:=H.typed64_at view 16 (14654%num) Logic.eq_refl.
 have T22104:=H.typed64_at view 52 (22104%num) Logic.eq_refl.
 have W22104:=@H.node_width choices phase [::] te store (22104%num) _ 64 N22104 T22104.
 have E22105:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22105 view Address.
 have E22104:=value_22104 view Address.
 have [Q22102 E22102]:=P.node_legacy choices phase [::] te store (22102%num) _ N22102 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22102.
 cbn [L.type_of_fexpr] in E22102.
 rewrite T14654 T22104 in E22102.
 rewrite !zext0 E22105 H.zero_singleton negbK in E22102.
 change (Store.acc (22102%num) store=C.fit (Fuint 64) (Store.acc (22104%num) store)) in E22102.
 rewrite (P.fit_at_width _ _ W22104) E22104 in E22102.
 exact E22102.
Qed.
Lemma value_22100 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22100%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22100:=H.node_at view 165 (22100%num) _ Logic.eq_refl.
 have N22102:=H.node_at view 164 (22102%num) _ Logic.eq_refl.
 have T14640:=H.typed64_at view 15 (14640%num) Logic.eq_refl.
 have T22102:=H.typed64_at view 53 (22102%num) Logic.eq_refl.
 have W22102:=@H.node_width choices phase [::] te store (22102%num) _ 64 N22102 T22102.
 have E22103:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22103 view Address.
 have E22102:=value_22102 view Address.
 have [Q22100 E22100]:=P.node_legacy choices phase [::] te store (22100%num) _ N22100 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22100.
 cbn [L.type_of_fexpr] in E22100.
 rewrite T14640 T22102 in E22100.
 rewrite !zext0 E22103 H.zero_singleton negbK in E22100.
 change (Store.acc (22100%num) store=C.fit (Fuint 64) (Store.acc (22102%num) store)) in E22100.
 rewrite (P.fit_at_width _ _ W22102) E22102 in E22100.
 exact E22100.
Qed.
Lemma value_22098 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22098%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22098:=H.node_at view 166 (22098%num) _ Logic.eq_refl.
 have N22100:=H.node_at view 165 (22100%num) _ Logic.eq_refl.
 have T14638:=H.typed64_at view 0 (14638%num) Logic.eq_refl.
 have T22100:=H.typed64_at view 54 (22100%num) Logic.eq_refl.
 have W22100:=@H.node_width choices phase [::] te store (22100%num) _ 64 N22100 T22100.
 have E22101:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22101 view Address.
 have E22100:=value_22100 view Address.
 have [Q22098 E22098]:=P.node_legacy choices phase [::] te store (22098%num) _ N22098 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22098.
 cbn [L.type_of_fexpr] in E22098.
 rewrite T14638 T22100 in E22098.
 rewrite !zext0 E22101 H.zero_singleton negbK in E22098.
 change (Store.acc (22098%num) store=C.fit (Fuint 64) (Store.acc (22100%num) store)) in E22098.
 rewrite (P.fit_at_width _ _ W22100) E22100 in E22098.
 exact E22098.
Qed.
Lemma value_22096 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22096%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22096:=H.node_at view 167 (22096%num) _ Logic.eq_refl.
 have N22098:=H.node_at view 166 (22098%num) _ Logic.eq_refl.
 have T14636:=H.typed64_at view 14 (14636%num) Logic.eq_refl.
 have T22098:=H.typed64_at view 55 (22098%num) Logic.eq_refl.
 have W22098:=@H.node_width choices phase [::] te store (22098%num) _ 64 N22098 T22098.
 have E22099:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22099 view Address.
 have E22098:=value_22098 view Address.
 have [Q22096 E22096]:=P.node_legacy choices phase [::] te store (22096%num) _ N22096 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22096.
 cbn [L.type_of_fexpr] in E22096.
 rewrite T14636 T22098 in E22096.
 rewrite !zext0 E22099 H.zero_singleton negbK in E22096.
 change (Store.acc (22096%num) store=C.fit (Fuint 64) (Store.acc (22098%num) store)) in E22096.
 rewrite (P.fit_at_width _ _ W22098) E22098 in E22096.
 exact E22096.
Qed.
Lemma value_22094 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22094%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22094:=H.node_at view 168 (22094%num) _ Logic.eq_refl.
 have N22096:=H.node_at view 167 (22096%num) _ Logic.eq_refl.
 have T14634:=H.typed64_at view 13 (14634%num) Logic.eq_refl.
 have T22096:=H.typed64_at view 56 (22096%num) Logic.eq_refl.
 have W22096:=@H.node_width choices phase [::] te store (22096%num) _ 64 N22096 T22096.
 have E22097:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22097 view Address.
 have E22096:=value_22096 view Address.
 have [Q22094 E22094]:=P.node_legacy choices phase [::] te store (22094%num) _ N22094 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22094.
 cbn [L.type_of_fexpr] in E22094.
 rewrite T14634 T22096 in E22094.
 rewrite !zext0 E22097 H.zero_singleton negbK in E22094.
 change (Store.acc (22094%num) store=C.fit (Fuint 64) (Store.acc (22096%num) store)) in E22094.
 rewrite (P.fit_at_width _ _ W22096) E22096 in E22094.
 exact E22094.
Qed.
Lemma value_22092 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22092%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22092:=H.node_at view 169 (22092%num) _ Logic.eq_refl.
 have N22094:=H.node_at view 168 (22094%num) _ Logic.eq_refl.
 have T14632:=H.typed64_at view 12 (14632%num) Logic.eq_refl.
 have T22094:=H.typed64_at view 57 (22094%num) Logic.eq_refl.
 have W22094:=@H.node_width choices phase [::] te store (22094%num) _ 64 N22094 T22094.
 have E22095:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22095 view Address.
 have E22094:=value_22094 view Address.
 have [Q22092 E22092]:=P.node_legacy choices phase [::] te store (22092%num) _ N22092 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22092.
 cbn [L.type_of_fexpr] in E22092.
 rewrite T14632 T22094 in E22092.
 rewrite !zext0 E22095 H.zero_singleton negbK in E22092.
 change (Store.acc (22092%num) store=C.fit (Fuint 64) (Store.acc (22094%num) store)) in E22092.
 rewrite (P.fit_at_width _ _ W22094) E22094 in E22092.
 exact E22092.
Qed.
Lemma value_22090 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22090%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22090:=H.node_at view 170 (22090%num) _ Logic.eq_refl.
 have N22092:=H.node_at view 169 (22092%num) _ Logic.eq_refl.
 have T14630:=H.typed64_at view 11 (14630%num) Logic.eq_refl.
 have T22092:=H.typed64_at view 58 (22092%num) Logic.eq_refl.
 have W22092:=@H.node_width choices phase [::] te store (22092%num) _ 64 N22092 T22092.
 have E22093:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22093 view Address.
 have E22092:=value_22092 view Address.
 have [Q22090 E22090]:=P.node_legacy choices phase [::] te store (22090%num) _ N22090 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22090.
 cbn [L.type_of_fexpr] in E22090.
 rewrite T14630 T22092 in E22090.
 rewrite !zext0 E22093 H.zero_singleton negbK in E22090.
 change (Store.acc (22090%num) store=C.fit (Fuint 64) (Store.acc (22092%num) store)) in E22090.
 rewrite (P.fit_at_width _ _ W22092) E22092 in E22090.
 exact E22090.
Qed.
Lemma value_22088 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22088%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22088:=H.node_at view 171 (22088%num) _ Logic.eq_refl.
 have N22090:=H.node_at view 170 (22090%num) _ Logic.eq_refl.
 have T14628:=H.typed64_at view 10 (14628%num) Logic.eq_refl.
 have T22090:=H.typed64_at view 59 (22090%num) Logic.eq_refl.
 have W22090:=@H.node_width choices phase [::] te store (22090%num) _ 64 N22090 T22090.
 have E22091:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22091 view Address.
 have E22090:=value_22090 view Address.
 have [Q22088 E22088]:=P.node_legacy choices phase [::] te store (22088%num) _ N22088 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22088.
 cbn [L.type_of_fexpr] in E22088.
 rewrite T14628 T22090 in E22088.
 rewrite !zext0 E22091 H.zero_singleton negbK in E22088.
 change (Store.acc (22088%num) store=C.fit (Fuint 64) (Store.acc (22090%num) store)) in E22088.
 rewrite (P.fit_at_width _ _ W22090) E22090 in E22088.
 exact E22088.
Qed.
Lemma value_22086 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22086%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22086:=H.node_at view 172 (22086%num) _ Logic.eq_refl.
 have N22088:=H.node_at view 171 (22088%num) _ Logic.eq_refl.
 have T14626:=H.typed64_at view 9 (14626%num) Logic.eq_refl.
 have T22088:=H.typed64_at view 60 (22088%num) Logic.eq_refl.
 have W22088:=@H.node_width choices phase [::] te store (22088%num) _ 64 N22088 T22088.
 have E22089:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22089 view Address.
 have E22088:=value_22088 view Address.
 have [Q22086 E22086]:=P.node_legacy choices phase [::] te store (22086%num) _ N22086 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22086.
 cbn [L.type_of_fexpr] in E22086.
 rewrite T14626 T22088 in E22086.
 rewrite !zext0 E22089 H.zero_singleton negbK in E22086.
 change (Store.acc (22086%num) store=C.fit (Fuint 64) (Store.acc (22088%num) store)) in E22086.
 rewrite (P.fit_at_width _ _ W22088) E22088 in E22086.
 exact E22086.
Qed.
Lemma value_22084 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (22084%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N22084:=H.node_at view 173 (22084%num) _ Logic.eq_refl.
 have N22086:=H.node_at view 172 (22086%num) _ Logic.eq_refl.
 have T14624:=H.typed64_at view 8 (14624%num) Logic.eq_refl.
 have T22086:=H.typed64_at view 61 (22086%num) Logic.eq_refl.
 have W22086:=@H.node_width choices phase [::] te store (22086%num) _ 64 N22086 T22086.
 have E22087:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22087 view Address.
 have E22086:=value_22086 view Address.
 have [Q22084 E22084]:=P.node_legacy choices phase [::] te store (22084%num) _ N22084 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E22084.
 cbn [L.type_of_fexpr] in E22084.
 rewrite T14624 T22086 in E22084.
 rewrite !zext0 E22087 H.zero_singleton negbK in E22084.
 change (Store.acc (22084%num) store=C.fit (Fuint 64) (Store.acc (22086%num) store)) in E22084.
 rewrite (P.fit_at_width _ _ W22086) E22086 in E22084.
 exact E22084.
Qed.
Lemma value_21974 {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc (15513%num)(C.current_values(V.view_state view))=from_nat 12 769 ->
 Store.acc (21974%num)(C.current_values(V.view_state view))=
 Store.acc (14662%num) (C.current_values(V.view_state view)).
Proof.
 move=>Address. pose store:=C.current_values(V.view_state view). pose te:=V.view_types view.
 have N21974:=H.node_at view 174 (21974%num) _ Logic.eq_refl.
 have N22084:=H.node_at view 173 (22084%num) _ Logic.eq_refl.
 have T14622:=H.typed64_at view 7 (14622%num) Logic.eq_refl.
 have T22084:=H.typed64_at view 62 (22084%num) Logic.eq_refl.
 have W22084:=@H.node_width choices phase [::] te store (22084%num) _ 64 N22084 T22084.
 have E22085:=ReferenceMisaReadGuards.ReferenceMisaReadGuards.value_22085 view Address.
 have E22084:=value_22084 view Address.
 have [Q21974 E21974]:=P.node_legacy choices phase [::] te store (21974%num) _ N21974 Logic.eq_refl.
 rewrite P.value_mux !P.value_ref ?P.value_literal in E21974.
 cbn [L.type_of_fexpr] in E21974.
 rewrite T14622 T22084 in E21974.
 rewrite !zext0 E22085 H.zero_singleton negbK in E21974.
 change (Store.acc (21974%num) store=C.fit (Fuint 64) (Store.acc (22084%num) store)) in E21974.
 rewrite (P.fit_at_width _ _ W22084) E22084 in E21974.
 exact E21974.
Qed.
Print Assumptions value_21974.
End ReferenceMisaReadData64.
